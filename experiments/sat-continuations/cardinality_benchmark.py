"""Compare explicit tables with symbolic count rules and mixed XOR relations."""
from dataclasses import asdict
import datetime
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time

from cardinality import check_conflict
from cnf import normalize, variables
from composition import Compiler, WidthLimit
from composition_benchmark import complete_nae
from families import random_three
from reference import solve_reference
from test_cardinality import bounded_parity, monotone_family

ROOT = Path(__file__).resolve().parent


def worker(case):
    started = time.perf_counter()
    family, n = case["family"], case["size"]
    keep = ()
    if family in ("nae", "nae-missing"):
        cnf = complete_nae(n)
        if family == "nae-missing":
            removed = next(c for c in cnf if all(x > 0 for x in c))
            cnf = normalize(c for c in cnf if c != removed)
    elif family in ("bounded-parity", "bounded-parity-decision"):
        cnf, keep = bounded_parity(n)
        if family == "bounded-parity-decision":
            keep = ()
    elif family == "at-most-two":
        cnf = monotone_family(range(1, n+1), 3, False)
        keep = tuple(range(1, n+1))
    else:
        cnf = random_three(n, round(4.3*n), 71)
    prepared = time.perf_counter()
    compiler = Compiler(max_arity=case["max_arity"], symbolic_counts=case["counts"], symbolic_blocks=False)
    try:
        compiled = compiler.compile(cnf, keep=keep)
        if keep:
            for weight in (0, 1, 2, 3, n):
                boundary = {v: v <= weight for v in keep}
                expected = weight == 1 if family == "bounded-parity" else weight <= 2
                assert compiled.accepts(boundary) == expected
                assert (compiled.extend(boundary) is not None) == expected
            status = "COMPILED"
        else:
            model = compiled.extend({})
            status = "SAT" if model is not None else "UNSAT"
            if family == "nae":
                assert status == "UNSAT"
            elif family == "nae-missing":
                assert status == "SAT"
            elif family == "bounded-parity-decision":
                assert model is not None and sum(model[v] for v in range(1, n+1)) == 1
        result = dict(status=status, stats=compiled.stats)
        if family == "nae" and case["counts"]:
            assert check_conflict(cnf, tuple(compiler.families))
            result["certificate_checked"] = True
    except WidthLimit as limit:
        result = dict(status="WIDTH_LIMIT", required_arity=limit.width, stats=compiler.stats)
    finished = time.perf_counter()
    if family == "random" and result["status"] != "WIDTH_LIMIT":
        assert (solve_reference(cnf) is not None) == (result["status"] == "SAT")
    result.update(variables=len(variables(cnf)), clauses=len(cnf), boundary_variables=len(keep),
                  generation_seconds=prepared-started, solve_check_seconds=finished-prepared,
                  total_seconds=finished-started,
                  cnf_sha256=hashlib.sha256(repr(cnf).encode()).hexdigest())
    print(json.dumps(result))


def main():
    if len(sys.argv) == 2:
        worker(json.loads(sys.argv[1]))
        return
    cases = [dict(family="nae", size=n, counts=enabled, max_arity=3 if enabled else 16)
             for n in (10, 16, 18) for enabled in (False, True)]
    cases += [dict(family="nae", size=n, counts=True, max_arity=3) for n in (40, 80)]
    cases += [dict(family="nae-missing", size=5, counts=enabled, max_arity=8) for enabled in (False, True)]
    cases += [dict(family="bounded-parity", size=n, counts=True, max_arity=3) for n in (10, 30, 80)]
    cases += [dict(family="bounded-parity", size=n, counts=False, max_arity=12) for n in (10, 30)]
    cases += [dict(family="bounded-parity-decision", size=n, counts=enabled, max_arity=3 if enabled else 12)
              for n in (10, 30) for enabled in (False, True)]
    cases += [dict(family="bounded-parity-decision", size=80, counts=True, max_arity=3)]
    cases += [dict(family="at-most-two", size=n, counts=True, max_arity=3) for n in (40, 80)]
    cases += [dict(family="random", size=n, counts=enabled, max_arity=16)
              for n in (14, 18, 22) for enabled in (False, True)]
    rows = []
    for case in cases:
        try:
            process = subprocess.run([sys.executable, str(Path(__file__)), json.dumps(case)],
                                     cwd=ROOT, capture_output=True, text=True, timeout=8, check=True)
            result = json.loads(process.stdout)
        except subprocess.TimeoutExpired:
            result = dict(status="TIME_LIMIT", timeout_seconds=8)
        rows.append(dict(case=case, **result))
        stats = result.get("stats", {})
        print(case, result["status"], round(result.get("total_seconds", 8), 5),
              "rows", stats.get("evaluated_rows"), "families", stats.get("count_families"), flush=True)
    files = ["cardinality.py", "relations.py", "composition.py", "test_cardinality.py", "test_composition.py",
             "cardinality_benchmark.py", "composition_benchmark.py", "families.py", "cnf.py", "reference.py",
             "CardinalityProof.lean", "models/cardinality.maude"]
    report = dict(recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(), cases=rows,
                  timeout_seconds=8,
                  sources={p: hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in files})
    (ROOT/"evidence/cardinality-benchmarks.json").write_text(json.dumps(report, indent=2)+"\n")
    cnf = complete_nae(8)
    compiler = Compiler(max_arity=3)
    assert compiler.compile(cnf).extend({}) is None
    assert check_conflict(cnf, tuple(compiler.families))
    certificate = dict(cnf=cnf, families=[asdict(f) for f in compiler.families])
    (ROOT/"evidence/cardinality-certificate.json").write_text(json.dumps(certificate, indent=2)+"\n")


if __name__ == "__main__":
    main()
