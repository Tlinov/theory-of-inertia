"""CaDiCaL (bundled with the project's own Lean toolchain) on the project's random 3-CNF generator."""
import json
import os
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, "/Users/amir/Desktop/Теория периодической инерции/experiments/sat-continuations")
from families import random_three  # noqa: E402

CAD = os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/cadical")
rows = []
for n in (50, 60, 80, 100, 150, 200, 250, 300, 350, 400, 450):
    cnf = random_three(n, round(4.3 * n), 71)
    with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False, dir=sys.argv[1]) as f:
        f.write(f"p cnf {n} {len(cnf)}\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in cnf))
    t0 = time.perf_counter()
    try:
        r = subprocess.run([CAD, "-q", "-n", f.name], capture_output=True, text=True, timeout=240)
        answer = {10: "SAT", 20: "UNSAT"}.get(r.returncode, str(r.returncode))
    except subprocess.TimeoutExpired:
        answer = "TIMEOUT"
    os.unlink(f.name)
    row = dict(n=n, clauses=len(cnf), answer=answer, seconds=round(time.perf_counter() - t0, 3))
    print(json.dumps(row), flush=True)
    rows.append(row)
json.dump(rows, open(sys.argv[2], "w"), indent=1)
