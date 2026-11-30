"""Does the 'phase response' walk beat the generic birthday bound?

Uses the project's own run_response_walk and field/curve boundaries unchanged.
Control: the same walk, the child chosen by SHA-256 of the point instead of by
the field response. Baseline: sqrt(pi q / 2), the expected rho collision time.
"""
import hashlib
import json
import math
import random
import statistics
import sys

sys.path.insert(0, "/Users/amir/Desktop/Теория периодической инерции/experiments/quantum-continuations")
from phase_response import CurveResponse, run_response_walk  # noqa: E402
from response_controls import MultiplicativeResponse, SmallCurve, SmallField  # noqa: E402

rng = random.Random(20261102)


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


class Hashed:
    """Same boundary; the response is replaced by a hash of the point."""

    def __init__(self, inner):
        self.inner = inner
        self.order = inner.order
        self.generator = inner.generator
        self.target = inner.target

    def combine(self, a, b):
        return self.inner.combine(a, b)

    def repeat(self, p, k):
        return self.inner.repeat(p, k)

    def action(self, a, b):
        return self.inner.action(a, b)

    def probe(self, point):
        h = hashlib.sha256(repr(point).encode()).digest()[0] % 8
        return point, ((8, 0, h),)

    @staticmethod
    def export(point):
        return point


def contacts(boundary, limit):
    r = run_response_walk(boundary, limit)
    return len(r["contacts"]) if r["witness"] else None


def summary(q, runs):
    done = [x for x in runs if x is not None]
    return dict(
        median=statistics.median(done) if done else None,
        mean=round(statistics.fmean(done), 1) if done else None,
        solved=len(done),
        total=len(runs),
    )


def slope(rows, key):
    pts = [(math.log2(r["order"]), math.log2(r[key]["mean"])) for r in rows if r[key]["mean"]]
    mx = sum(x for x, _ in pts) / len(pts)
    my = sum(y for _, y in pts) / len(pts)
    return sum((x - mx) * (y - my) for x, y in pts) / sum((x - mx) ** 2 for x, _ in pts)


def primitive_root(p, factors):
    g = 2
    while any(pow(g, (p - 1) // f, p) == 1 for f in factors):
        g += 1
    return g


def field_case(bits, targets):
    while True:
        q = rng.getrandbits(bits) | (1 << (bits - 1)) | 1
        if is_prime(q) and is_prime(42 * q + 1):
            break
    p = 42 * q + 1
    field = SmallField(p, primitive_root(p, (2, 3, 7, q)))
    limit = max(4096, int(30 * math.sqrt(q)))
    g = pow(field.primitive, (p - 1) // q, p)
    resp, hashed = [], []
    for _ in range(targets):
        d = rng.randrange(2, q)
        boundary = MultiplicativeResponse(field, q, pow(g, d, p))
        resp.append(contacts(boundary, limit))
        hashed.append(contacts(Hashed(boundary), limit))
    return dict(kind="field", order=q, prime=p, sqrt_pi_q_over_2=round(math.sqrt(math.pi * q / 2), 1),
                response=summary(q, resp), hashed=summary(q, hashed))


def legendre(a, p):
    return pow(a % p, (p - 1) // 2, p)


def curve_order(p):
    total = 1
    for x in range(p):
        v = (x * x * x + 7) % p
        if v == 0:
            total += 1
        elif legendre(v, p) == 1:
            total += 2
    return total


def sqrt_mod(a, p):
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    # Tonelli-Shanks
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 0, t
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, b * b % p, t * b * b % p, r * b % p
    return r


def curve_case(bits, targets):
    """y^2 = x^3 + 7, the secp256k1 form, over a small prime with p-1 divisible by 42."""
    while True:
        p = (rng.getrandbits(bits) | (1 << (bits - 1))) // 42 * 42 + 1
        if not is_prime(p):
            continue
        n = curve_order(p)
        cof = 1
        for f in (2, 3, 5, 7, 11, 13):
            while n % (cof * f) == 0 and not is_prime(n // cof):
                cof *= f
        q = n // cof
        if is_prime(q) and q > (1 << (bits - 4)):
            break
    factors = [2, 3, 7]
    m = (p - 1)
    for f in factors:
        while m % f == 0:
            m //= f
    f = 5
    while f * f <= m:
        if m % f == 0:
            factors.append(f)
            while m % f == 0:
                m //= f
        f += 2
    if m > 1:
        factors.append(m)
    field = SmallField(p, primitive_root(p, factors))
    base = SmallCurve(field, None, None)
    while True:
        x = rng.randrange(1, p)
        v = (x * x * x + 7) % p
        if v and legendre(v, p) == 1:
            g = base.repeat((x, sqrt_mod(v, p)), cof)
            if g is not None:
                break
    limit = max(4096, int(30 * math.sqrt(q)))
    resp, hashed = [], []
    for _ in range(targets):
        d = rng.randrange(2, q)
        curve = SmallCurve(field, g, base.repeat(g, d))
        boundary = CurveResponse(curve, q)
        resp.append(contacts(boundary, limit))
        hashed.append(contacts(Hashed(boundary), limit))
    return dict(kind="curve", order=q, prime=p, sqrt_pi_q_over_2=round(math.sqrt(math.pi * q / 2), 1),
                response=summary(q, resp), hashed=summary(q, hashed))


out = dict(field=[], curve=[])
for bits in (10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30):
    row = field_case(bits, 60)
    out["field"].append(row)
    print(json.dumps(row), flush=True)
for bits in (12, 14, 16, 18, 20, 22):
    row = curve_case(bits, 40)
    out["curve"].append(row)
    print(json.dumps(row), flush=True)
for kind in ("field", "curve"):
    out[f"{kind}_slope_response"] = round(slope(out[kind], "response"), 3)
    out[f"{kind}_slope_hashed"] = round(slope(out[kind], "hashed"), 3)
print(json.dumps({k: v for k, v in out.items() if "slope" in k}))
json.dump(out, open(sys.argv[1], "w"), indent=1)
