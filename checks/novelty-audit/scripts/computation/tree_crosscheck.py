"""Tree DP against brute force and against calc on the project's own model."""
import importlib.util
import json
import re
import subprocess
import sys
import time

AUDIT = sys.argv[1]
spec = importlib.util.spec_from_file_location("experiment_copy", sys.argv[2])
sys.argv = ["tree_dp"]
source = open(f"{AUDIT}/tree_dp.py").read().split("stored = json.load")[0]
ns = {}
exec(compile(source, "tree_dp_prefix", "exec"), ns)
phases, tree, amplitude = ns["phases"], ns["depth_first_tree"], ns["amplitude"]
turn, add = ns["turn"], ns["add"]


def brute(values, parents):
    n = len(values)
    total = (0, 0, 0, 0)
    for x in range(1 << n):
        bits = [(x >> i) & 1 for i in range(n)]
        k = sum(values[i] * bits[i] for i in range(n))
        k += 4 * sum(bits[c] * bits[p] for c, p in enumerate(parents, 1))
        total = add(total, turn((1, 0, 0, 0), k))
    return total


for n in (3, 7, 15):
    v, p = phases(n), tree(n)
    assert amplitude(v, p) == brute(v, p), n
print("tree DP equals brute-force path sum for n=3,7,15")


def expression(values, parents):
    children = [[] for _ in values]
    for child, parent in enumerate(parents, 1):
        children[parent].append(child)

    def node(i):
        nested = " ; ".join(node(j) for j in children[i]) or "empty"
        return f"node({values[i] % 8},{nested})"

    return f"finish(holdTree({node(0)}))"


for n in (31, 63, 127, 255):
    v, p = phases(n), tree(n)
    t0 = time.perf_counter()
    out = subprocess.run(
        ["/Users/amir/.local/bin/calc", "--workspace", f"{AUDIT}/calcspace", "eval",
         "--source", f"{AUDIT}/calcspace/models/phase-returns.maude",
         "--wall-ms", "120000", "--output-bytes", "16777216", "--json",
         "--case", f"t={expression(v, p)}"],
        capture_output=True, text=True, timeout=180)
    elapsed = time.perf_counter() - t0
    row = json.loads(out.stdout)["cases"][0]
    text = row["outcome"]["term"]["text"]
    calc_coeffs = tuple(int(x) for x in re.fullmatch(r"amp\((.*)\)", text.strip(), re.S).group(1).split(","))
    mine = amplitude(v, p)
    print(json.dumps(dict(n=n, calc_seconds=round(elapsed, 3), equal=calc_coeffs == mine,
                          calc_bits=[abs(c).bit_length() for c in calc_coeffs],
                          dp_bits=[abs(c).bit_length() for c in mine])))
