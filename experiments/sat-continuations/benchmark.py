"""Reproducible cold-solver cases, isolated by subprocess with an external limit."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import platform
import resource
import subprocess
import sys
import time

from bdd import Diagram, FactoredDiagram
from cnf import evaluate, variables, write_dimacs
from families import equality, pigeonhole, random_three, tseitin
from solver import Solver

ROOT = Path(__file__).resolve().parent


def run_case(case):
    start = time.perf_counter()
    family, size = case["family"], case["size"]
    if family == "equality":
        cnf = equality(size, strict_three=True)
        expected = "SAT"
    elif family == "tseitin":
        cnf = tseitin(size, case.get("seed", 20261101), case.get("unsat", True))
        expected = "UNSAT" if case.get("unsat", True) else "SAT"
    elif family == "pigeonhole":
        cnf = pigeonhole(size)
        expected = "UNSAT"
    else:
        cnf = random_three(size, round(4.3 * size), case["seed"])
        expected = None
    generated = time.perf_counter()
    method = case["method"]
    if method == "factored_bdd":
        graph = FactoredDiagram(cnf)
        status = "SAT" if all(g.root != 0 for g in graph.forms.values()) else "UNSAT"
        stats = graph.stats()
        witness_valid = None
    elif method.startswith("bdd"):
        if method == "bdd_blocked":
            order = range(1, 3 * size + 1)
        else:
            order = [v for i in range(1, size + 1) for v in (i, size + i, 2 * size + i)]
        graph = Diagram(cnf, order)
        status = "SAT" if graph.root else "UNSAT"
        stats = dict(nodes=len(graph.reachable()), cached_residuals=len(graph.memo),
                     frontier=len(graph.frontier(range(1, size + 1))))
        witness_valid = None
    else:
        solver = Solver(xor=method != "relational_no_xor")
        witness = solver.solve(cnf)
        status = "SAT" if witness is not None else "UNSAT"
        stats = solver.stats
        witness_valid = evaluate(cnf, witness) if witness is not None else None
    finished = time.perf_counter()
    if expected is not None and status != expected:
        raise AssertionError((case, expected, status))
    if family == "equality" and method == "bdd_blocked":
        assert stats["frontier"] == 2 ** size
        assert stats["nodes"] == 3 * 2 ** size - 3
    if family == "equality" and method == "bdd_interleaved":
        assert stats["nodes"] == 3 * size
    if family == "equality" and method == "factored_bdd":
        assert stats == dict(shared_forms=1, participations=size,
                             shared_nodes=3, binding_entries=3 * size)
    memory = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    if sys.platform != "darwin":
        memory *= 1024
    digest = hashlib.sha256(repr(cnf).encode()).hexdigest()
    return dict(case=case, status=status, expected=expected, variables=len(variables(cnf)),
                clauses=len(cnf), literal_occurrences=sum(map(len, cnf)),
                formula_sha256=digest, witness_valid=witness_valid,
                generation_seconds=generated - start, solve_seconds=finished - generated,
                total_seconds=finished - start, process_peak_bytes=memory, stats=stats)


def cases():
    for size in (2, 4, 6, 8, 10, 12, 14):
        for method in ("bdd_blocked", "bdd_interleaved", "factored_bdd", "relational"):
            yield dict(family="equality", size=size, method=method)
    for size in (100, 1000):
        yield dict(family="equality", size=size, method="relational")
    for size in (12, 20, 28, 36, 48):
        for method in ("relational_no_xor", "relational"):
            yield dict(family="tseitin", size=size, seed=20261101, method=method)
    for size in (100, 1000):
        yield dict(family="tseitin", size=size, seed=20261101, method="relational")
    for size in (3, 4, 5, 6, 7, 8):
        yield dict(family="pigeonhole", size=size, method="relational")
    for size in (20, 30, 40, 50):
        for seed in (71, 72):
            yield dict(family="random", size=size, seed=seed, method="relational")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--case", help="one JSON case")
    parser.add_argument("--timeout", type=float, default=10)
    parser.add_argument("--factored-only", action="store_true")
    args = parser.parse_args()
    if args.case:
        print(json.dumps(run_case(json.loads(args.case)), sort_keys=True))
        return
    evidence = ROOT / "evidence"
    evidence.mkdir(exist_ok=True)
    rows = []
    selected = ([dict(family="equality", size=n, method="factored_bdd")
                 for n in (2, 4, 6, 8, 10, 12, 14, 100, 1000)]
                if args.factored_only else cases())
    report_name = "factored-benchmarks.json" if args.factored_only else "benchmarks.json"
    for case in selected:
        try:
            child = subprocess.run([sys.executable, str(Path(__file__)), "--case", json.dumps(case)],
                                   text=True, capture_output=True, timeout=args.timeout)
            if child.returncode:
                raise RuntimeError(child.stderr)
            row = json.loads(child.stdout)
        except subprocess.TimeoutExpired:
            row = dict(case=case, status="LIMIT", limit_seconds=args.timeout)
        rows.append(row)
        (evidence / report_name).write_text(json.dumps(dict(
            python=sys.version, platform=platform.platform(), external_timeout=args.timeout,
            cases=rows), indent=2) + "\n")
        print(case["family"], case["size"], case["method"], row["status"],
              round(row.get("total_seconds", args.timeout), 4), row.get("stats", {}), flush=True)
    examples = ROOT / "examples"
    examples.mkdir(exist_ok=True)
    write_dimacs(examples / "equality-8.cnf", equality(8, strict_three=True))
    write_dimacs(examples / "parity-20-unsat.cnf", tseitin(20, 20261101))
    write_dimacs(examples / "pigeonhole-6-unsat.cnf", pigeonhole(6))


if __name__ == "__main__":
    main()
