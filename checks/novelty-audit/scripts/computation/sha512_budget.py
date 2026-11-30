"""Same solver, ten times the budget; plain brute force for comparison."""
import hashlib
import json
import subprocess
import sys
import time

PROJECT = "/Users/amir/Desktop/Теория периодической инерции/experiments/sat-continuations"
CHILD = r"""
import json, sys
sys.path.insert(0, sys.argv[1])
from sha512_continuations import recover_message_bits
rounds = int(sys.argv[2]); word = int(sys.argv[3]); k = int(sys.argv[4]); extra = json.loads(sys.argv[5])
coords = [tuple(c) for c in extra] + [(word, b) for b in range(64 - k, 64)]
try:
    r = recover_message_bits(rounds=rounds, hidden_bit_coords=coords, max_nodes=3000000, max_edges=30000000, max_cofactors=30000000)
    print(json.dumps(dict(status="recovered", seconds=r["elapsed_sec"])))
except Exception as e:
    print(json.dumps(dict(status=type(e).__name__, detail=str(e)[:100])))
"""
LIMIT = 900
W2_8 = [[w, b] for w in range(2, 9) for b in range(64)]
results = []
for name, rounds, word, k, extra in [
    ("R80_top2_W0", 80, 0, 2, []),
    ("R80_top3_W0", 80, 0, 3, []),
    ("R80_top4_W0", 80, 0, 4, []),
    ("R24_top4_W0", 24, 0, 4, []),
    ("R17_W2-W8+top7_W9", 17, 9, 7, W2_8),
    ("R17_W2-W8+top8_W9", 17, 9, 8, W2_8),
]:
    t0 = time.time()
    try:
        out = subprocess.run([sys.executable, "-B", "-c", CHILD, PROJECT, str(rounds), str(word), str(k), json.dumps(extra)],
                             capture_output=True, text=True, timeout=LIMIT)
        row = json.loads(out.stdout.strip().splitlines()[-1])
    except subprocess.TimeoutExpired:
        row = dict(status="timeout", limit_seconds=LIMIT)
    row.update(case=name, budget="nodes=3e6 edges=3e7 cofactors=3e7", wall_seconds=round(time.time() - t0, 1))
    print(json.dumps(row), flush=True)
    results.append(row)

# Brute force through hashlib at full 80 rounds: first 3 bytes (24 bits) of the message hidden.
message = "Периодическая инерция: возврат без таблиц".encode()
target = hashlib.sha512(message).digest()
tail = message[3:]
t0 = time.perf_counter()
found = None
sha = hashlib.sha512
for x in range(1 << 24):
    if sha(x.to_bytes(3, "big") + tail).digest() == target:
        found = x
        break
elapsed = time.perf_counter() - t0
row = dict(case="R80_brute_force_24_bits_hashlib", found=found == int.from_bytes(message[:3], "big"), tried=x + 1, seconds=round(elapsed, 2))
print(json.dumps(row), flush=True)
results.append(row)
json.dump(results, open(sys.argv[1], "w"), indent=1)
