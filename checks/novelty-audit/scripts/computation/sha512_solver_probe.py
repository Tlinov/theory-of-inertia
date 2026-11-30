"""Run the project's own solver with the schedule hints removed.

Each case runs in a fresh process under a wall-clock limit. Nothing is written
into the project; the function called does not touch its evidence files.
"""
import json
import os
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

PROJECT = "/Users/amir/Desktop/Теория периодической инерции/experiments/sat-continuations"
LIMIT = int(os.environ.get("CASE_LIMIT", "240"))

CHILD = r"""
import json, sys
sys.path.insert(0, sys.argv[1])
from sha512_continuations import recover_message_bits
rounds = int(sys.argv[2]); coords = json.loads(sys.argv[3])
try:
    r = recover_message_bits(rounds=rounds, hidden_bit_coords=[tuple(c) for c in coords])
    print(json.dumps(dict(status="recovered", seconds=r["elapsed_sec"], nodes=r["dag_nodes"], open_schedule_bits=r["open_schedule_bits"])))
except RuntimeError as e:
    print(json.dumps(dict(status="no_solution_returned", detail=str(e)[:120])))
except Exception as e:
    print(json.dumps(dict(status=type(e).__name__, detail=str(e)[:160])))
"""


def words(first, last):
    return [(w, b) for w in range(first, last + 1) for b in range(64)]


def top(word, k):
    return [(word, b) for b in range(64 - k, 64)]


cases = []
for rounds in (17, 24, 32, 48, 64, 80):
    cases.append((f"R{rounds}_W0-W7_no_hints", rounds, words(0, 7)))
for rounds in (17, 18, 20, 24, 80):
    cases.append((f"R{rounds}_W0_only_no_hints", rounds, words(0, 0)))
for k in (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 24, 32, 64):
    cases.append((f"R17_W2-W8_plus_top{k}_of_W9", 17, words(2, 8) + top(9, k)))
for k in (1, 2, 4, 8, 12, 16, 20, 24, 32):
    cases.append((f"R80_top{k}_of_W0_no_hints", 80, top(0, k)))


def run(case):
    name, rounds, coords = case
    start = time.time()
    try:
        out = subprocess.run(
            [sys.executable, "-B", "-c", CHILD, PROJECT, str(rounds), json.dumps(coords)],
            capture_output=True, text=True, timeout=LIMIT,
        )
        last = out.stdout.strip().splitlines()[-1] if out.stdout.strip() else ""
        result = json.loads(last) if last else dict(status="crash", detail=out.stderr[-200:])
    except subprocess.TimeoutExpired:
        result = dict(status="timeout", limit_seconds=LIMIT)
    result.update(case=name, rounds=rounds, hidden_bits=len(coords), wall_seconds=round(time.time() - start, 2))
    print(json.dumps(result, ensure_ascii=False), flush=True)
    return result


with ThreadPoolExecutor(max_workers=int(os.environ.get("WORKERS", "6"))) as pool:
    results = list(pool.map(run, cases))
json.dump(results, open(sys.argv[1], "w"), ensure_ascii=False, indent=1)
