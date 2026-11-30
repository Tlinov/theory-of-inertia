"""Measure boundary composition, including input construction and all tables."""
import datetime
import hashlib
from itertools import combinations
import json
from pathlib import Path
import subprocess
import sys
import time

from composition import Compiler, WidthLimit
from cnf import normalize, variables
from families import random_three, tseitin
from reference import solve_reference
from test_composition import parity_boundary, repeated_relation

ROOT = Path(__file__).resolve().parent


def complete_nae(count):
    return normalize(clause for triple in combinations(range(1, count+1), 3)
                     for clause in (triple, tuple(-v for v in triple)))


def worker(case):
    started = time.perf_counter()
    family, size = case["family"], case["size"]
    keep = ()
    if family == "repeat":
        cnf, keep = repeated_relation(size)
    elif family == "boundary-xor":
        cnf, keep = parity_boundary(size)
    elif family == "closed-xor":
        cnf = tseitin(size, 71)
    elif family == "nae":
        cnf = complete_nae(size)
    else:
        cnf = random_three(size, round(4.3 * size), 71)
    generated = time.perf_counter()
    compiler = Compiler(max_arity=case.get("max_arity", 16), symbolic_xor=case.get("xor", True),
                        symbolic_counts=case.get("counts", False), symbolic_blocks=False,
                        reuse=case.get("reuse", True))
    try:
        compiled = compiler.compile(cnf, keep=keep)
        if keep:
            if family == "repeat":
                accepted = {v: v <= 2*size for v in keep}
                rejected = dict(accepted)
                rejected[size+1] = False
            else:
                accepted = {v: v == 1 for v in keep}
                rejected = {v: False for v in keep}
            assert compiled.extend(accepted) is not None
            assert compiled.extend(rejected) is None
            status = "COMPILED"
        else:
            status = "SAT" if compiled.extend({}) is not None else "UNSAT"
        result = dict(status=status, stats=compiled.stats)
    except WidthLimit as limit:
        result = dict(status="WIDTH_LIMIT", required_arity=limit.width, stats=compiler.stats)
    finished = time.perf_counter()
    if family in ("closed-xor", "nae") and result["status"] not in ("WIDTH_LIMIT",):
        assert result["status"] == "UNSAT"
    if family == "random" and result["status"] != "WIDTH_LIMIT":
        assert (solve_reference(cnf) is not None) == (result["status"] == "SAT")
    result.update(variables=len(variables(cnf)), clauses=len(cnf), boundary_variables=len(keep),
                  generation_seconds=generated-started, compile_check_seconds=finished-generated,
                  total_seconds=finished-started,
                  cnf_sha256=hashlib.sha256(repr(cnf).encode()).hexdigest())
    print(json.dumps(result))


def main():
    if len(sys.argv) == 2:
        worker(json.loads(sys.argv[1]))
        return
    cases = [dict(family="repeat", size=n, reuse=reuse) for n in (100, 1000) for reuse in (False, True)]
    cases += [dict(family="boundary-xor", size=n, xor=enabled, max_arity=12)
              for n in (8, 20, 100) for enabled in (False, True)]
    cases += [dict(family="closed-xor", size=n, max_arity=3) for n in (100, 500)]
    cases += [dict(family="nae", size=n, max_arity=16) for n in (6, 8, 10, 12, 14, 16, 18)]
    cases += [dict(family="random", size=n) for n in (10, 14, 18, 22)]
    rows = []
    for case in cases:
        try:
            process = subprocess.run([sys.executable, str(Path(__file__)), json.dumps(case)],
                                     cwd=ROOT, capture_output=True, text=True, timeout=8, check=True)
            result = json.loads(process.stdout)
        except subprocess.TimeoutExpired:
            result = dict(status="TIME_LIMIT", timeout_seconds=8)
        rows.append(dict(case=case, **result))
        print(case, result["status"], round(result.get("total_seconds", 8), 5),
              result.get("stats", {}), flush=True)
    sources = ["composition.py", "relations.py", "cardinality.py", "test_composition.py", "composition_benchmark.py", "CompositionProof.lean",
               "cnf.py", "families.py", "reference.py", "models/composition.maude"]
    report = dict(recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(), cases=rows,
                  timeout_seconds=8,
                  sources={p: hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in sources})
    (ROOT/"evidence/composition-benchmarks.json").write_text(json.dumps(report, indent=2)+"\n")


if __name__ == "__main__":
    main()
