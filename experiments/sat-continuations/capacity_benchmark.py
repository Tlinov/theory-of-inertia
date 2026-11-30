"""Reproduce capacity ablations with bounded external processes."""
from dataclasses import asdict
import datetime
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time

from capacity import check_certificate, derive
from cnf import evaluate, variables
from families import pigeonhole, random_three
from reference import solve_reference
from solver import Solver
from test_capacity import allocation

ROOT = Path(__file__).resolve().parent


def worker(case):
    started = time.perf_counter()
    size = case["size"]
    if case["family"] == "pigeonhole":
        cnf = pigeonhole(size)
    elif case["family"] == "allocation-sat":
        cnf = allocation([tuple(range(size)) for _ in range(size)])
    else:
        cnf = random_three(size, round(4.3 * size), case["seed"])
    prepared = time.perf_counter()
    solver = Solver(capacity=case["capacity"])
    result = solver.solve(cnf)
    finished = time.perf_counter()
    if result is not None and not evaluate(cnf, result):
        raise AssertionError("SAT witness rejected")
    expected = {"pigeonhole": False, "allocation-sat": True}.get(case["family"])
    reference_seconds = None
    if case["family"] == "random":
        ref_started = time.perf_counter()
        expected = solve_reference(cnf) is not None
        reference_seconds = time.perf_counter() - ref_started
    if (result is not None) != expected:
        raise AssertionError("Independent expected result disagrees")
    print(json.dumps(dict(status="SAT" if result is not None else "UNSAT", variables=len(variables(cnf)),
                          clauses=len(cnf), generation_seconds=prepared-started,
                          solve_seconds=finished-prepared, total_seconds=finished-started,
                          reference_seconds=reference_seconds, stats=solver.stats,
                          cnf_sha256=hashlib.sha256(repr(cnf).encode()).hexdigest())))


def main():
    if len(sys.argv) == 2:
        worker(json.loads(sys.argv[1]))
        return
    cases = [dict(family="pigeonhole", size=n, capacity=enabled)
             for n in (5, 6, 7, 8) for enabled in (False, True)]
    cases += [dict(family="pigeonhole", size=n, capacity=True) for n in (12, 20, 40, 60)]
    cases += [dict(family="allocation-sat", size=n, capacity=True) for n in (8, 20, 40)]
    cases += [dict(family="random", size=n, seed=seed, capacity=enabled)
              for n in (20, 30, 40, 50) for seed in (71, 72) for enabled in (False, True)]
    rows = []
    for case in cases:
        try:
            process = subprocess.run([sys.executable, str(Path(__file__)), json.dumps(case)],
                                     cwd=ROOT, capture_output=True, text=True, timeout=8, check=True)
            result = json.loads(process.stdout)
        except subprocess.TimeoutExpired:
            result = dict(status="LIMIT", timeout_seconds=8)
        rows.append(dict(case=case, **result))
        print(case, result["status"], round(result.get("total_seconds", 8), 5),
              "branches", result.get("stats", {}).get("branches"), flush=True)
    sources = sorted([*ROOT.glob("*.py"), *ROOT.glob("*.lean"), *ROOT.glob("models/*.maude")])
    report = dict(recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
                  timeout_seconds=8, cases=rows,
                  sources={str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in sources})
    (ROOT / "evidence/capacity-benchmarks.json").write_text(json.dumps(report, indent=2) + "\n")
    cnf = pigeonhole(8)
    certificate = derive(cnf).certificate
    if not check_certificate(cnf, certificate):
        raise AssertionError("Certificate replay failed")
    (ROOT / "evidence/capacity-php8-certificate.json").write_text(json.dumps(dict(
        cnf=cnf, certificate=asdict(certificate)), indent=2) + "\n")


if __name__ == "__main__":
    main()
