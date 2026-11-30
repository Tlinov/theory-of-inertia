"""Independent check of the project's SHA-512 ladder.

No solver, no project code. Constants are derived from primes and checked
against hashlib. Each project case is reproduced by word arithmetic only.
"""
import hashlib
import json
import math
import time

M = (1 << 64) - 1


def primes(n):
    out, k = [], 2
    while len(out) < n:
        if all(k % p for p in out if p * p <= k):
            out.append(k)
        k += 1
    return out


def icbrt(n):
    x = 1 << ((n.bit_length() + 2) // 3)
    while True:
        y = (2 * x + n // (x * x)) // 3
        if y >= x:
            return x
        x = y


K = [icbrt(p << 192) & M for p in primes(80)]
H0 = [math.isqrt(p << 128) & M for p in primes(8)]
rot = lambda x, r: ((x >> r) | (x << (64 - r))) & M
S0 = lambda a: rot(a, 28) ^ rot(a, 34) ^ rot(a, 39)
S1 = lambda e: rot(e, 14) ^ rot(e, 18) ^ rot(e, 41)
s0 = lambda x: rot(x, 1) ^ rot(x, 8) ^ (x >> 7)
s1 = lambda x: rot(x, 19) ^ rot(x, 61) ^ (x >> 6)
ch = lambda e, f, g: (e & f) ^ (~e & g & M)
maj = lambda a, b, c: (a & b) ^ (a & c) ^ (b & c)
T2 = lambda a, b, c: (S0(a) + maj(a, b, c)) & M


def expand(words, n):
    w = list(words)
    for t in range(16, n):
        w.append((s1(w[t - 2]) + w[t - 7] + s0(w[t - 15]) + w[t - 16]) & M)
    return w


def compress(words, rounds):
    w = expand(words, max(rounds, 16))
    a, b, c, d, e, f, g, h = H0
    for t in range(rounds):
        t1 = (h + S1(e) + ch(e, f, g) + K[t] + w[t]) & M
        t2 = T2(a, b, c)
        a, b, c, d, e, f, g, h = (t1 + t2) & M, a, b, c, (d + t1) & M, e, f, g
    return [(x + y) & M for x, y in zip(H0, (a, b, c, d, e, f, g, h))], w


def pad(message):
    raw = message.encode()
    block = raw + b"\x80" + bytes(111 - len(raw)) + (8 * len(raw)).to_bytes(16, "big")
    return [int.from_bytes(block[i:i + 8], "big") for i in range(0, 128, 8)]


def invert(digest, known, first, last, rounds):
    """Read hidden W[first..last] from the digest with subtraction only.

    `known` holds every W outside the gap, including W[16..rounds-1].
    a[t], e[t] are the state registers after round t-1 (a[0], e[0] = IV).
    """
    a, e = {}, {}
    for i in range(4):
        a[-i], e[-i] = H0[i], H0[4 + i]
        a[rounds - i] = (digest[i] - H0[i]) & M
        e[rounds - i] = (digest[4 + i] - H0[4 + i]) & M
    for t in range(first):  # forward through open words
        t1 = (e[t - 3] + S1(e[t]) + ch(e[t], e[t - 1], e[t - 2]) + K[t] + known[t]) & M
        a[t + 1] = (t1 + T2(a[t], a[t - 1], a[t - 2])) & M
        e[t + 1] = (a[t - 3] + t1) & M
    for t in range(rounds - 1, last, -1):  # backward through open words
        t1 = (a[t + 1] - T2(a[t], a[t - 1], a[t - 2])) & M
        a[t - 3] = (e[t + 1] - t1) & M
        e[t - 3] = (t1 - S1(e[t]) - ch(e[t], e[t - 1], e[t - 2]) - K[t] - known[t]) & M
    for t in range(last, first - 1, -1):  # registers needed inside the gap
        if t - 3 not in a:
            a[t - 3] = (e[t + 1] - a[t + 1] + T2(a[t], a[t - 1], a[t - 2])) & M
    for t in range(first, last + 1):
        if t + 1 not in e:
            t1 = (a[t + 1] - T2(a[t], a[t - 1], a[t - 2])) & M
            e[t + 1] = (a[t - 3] + t1) & M
    found = {}
    for t in range(first, last + 1):
        t1 = (a[t + 1] - T2(a[t], a[t - 1], a[t - 2])) & M
        found[t] = (t1 - e[t - 3] - S1(e[t]) - ch(e[t], e[t - 1], e[t - 2]) - K[t]) & M
    return found


def schedule_support(rounds):
    """Message words on which W[16..rounds-1] depend."""
    deps = {t: {t} for t in range(16)}
    for t in range(16, rounds):
        deps[t] = deps[t - 2] | deps[t - 7] | deps[t - 15] | deps[t - 16]
    return set().union(*(deps[t] for t in range(16, rounds))) if rounds > 16 else set()


MESSAGE = "Периодическая инерция: возврат без таблиц"
words = pad(MESSAGE)
digest80, _ = compress(words, 80)
assert hashlib.sha512(MESSAGE.encode()).digest() == b"".join(x.to_bytes(8, "big") for x in digest80)
report = {"constants_match_hashlib": True}

# 1. The 80-round row: the hints alone give the text; the digest is not read.
_, full = compress(words, 80)
hints = {t: full[t] for t in range(16, 80)}
start = time.perf_counter()
w = {t: words[t] for t in range(8, 16)} | hints
for t in range(23, 15, -1):
    w[t - 16] = (w[t] - s1(w[t - 2]) - w[t - 7] - s0(w[t - 15])) & M
elapsed = time.perf_counter() - start
report["r80_from_hints_only"] = dict(
    recovered_equal=[w[t] for t in range(8)] == words[:8],
    digest_used=False,
    hint_words_used=8,
    hint_bits_project_supplies=64 * 64,
    hidden_bits=512,
    seconds=elapsed,
    project_seconds=1.6825,
)

# 2. The "zero hints" ladder: the hidden words avoid the schedule altogether.
cases = [
    ("R1_W0_64b", 1, 0, 0),
    ("R2_W0_W1_128b", 2, 0, 1),
    ("R4_W0_W3_256b", 4, 0, 3),
    ("R8_W0_W7_512b", 8, 0, 7),
    ("R12_text_W0_W7_512b", 12, 0, 7),
    ("R16_text_W0_W7_512b", 16, 0, 7),
    ("R16_tail_W8_W15_512b", 16, 8, 15),
    ("R18_coupled_384b", 18, 3, 8),
    ("R19_coupled_320b", 19, 4, 8),
    ("R20_coupled_256b", 20, 5, 8),
    ("R21_coupled_192b", 21, 6, 8),
    ("R22_coupled_128b", 22, 7, 8),
    ("R23_coupled_64b", 23, 8, 8),
]
rows = []
for name, rounds, first, last in cases:
    digest, wr = compress(words, rounds)
    support = schedule_support(rounds)
    hidden = set(range(first, last + 1))
    known = {t: wr[t] for t in range(max(rounds, 16)) if t not in hidden}
    start = time.perf_counter()
    found = invert(digest, known, first, last, rounds)
    elapsed = time.perf_counter() - start
    rows.append(dict(
        case=name,
        hidden_words_in_schedule=sorted(hidden & support),
        recovered=all(found[t] == words[t] for t in hidden),
        microseconds=round(elapsed * 1e6, 1),
    ))
report["zero_hint_ladder"] = rows

# 3. R17 with k top bits of W9: the only cases touching the schedule.
rows = []
for k in (1, 2, 3, 4):
    digest, wr = compress(words, 17)
    hidden = set(range(2, 10))
    start = time.perf_counter()
    tried, solutions = 0, []
    low = words[9] & ((1 << (64 - k)) - 1)
    for top in range(1 << k):
        guess = low | (top << (64 - k))
        trial = list(words)
        trial[9] = guess
        w16 = (s1(trial[14]) + trial[9] + s0(trial[1]) + trial[0]) & M
        known = {t: trial[t] for t in range(16) if t not in hidden} | {16: w16}
        found = invert(digest, known, 2, 9, 17)
        tried += 1
        if found[9] == guess:
            solutions.append(found)
    elapsed = time.perf_counter() - start
    rows.append(dict(
        k=k,
        candidates_tried=tried,
        solutions=len(solutions),
        recovered=[all(s[t] == words[t] for t in range(2, 10)) for s in solutions],
        microseconds=round(elapsed * 1e6, 1),
    ))
report["r17_top_bits_of_w9"] = rows
print(json.dumps(report, ensure_ascii=False, indent=2))
