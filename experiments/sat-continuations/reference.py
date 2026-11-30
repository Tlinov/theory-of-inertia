"""Independent small reference DPLL, without normalization, sharing, or XOR code."""
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys
import time

from families import random_three


def solve_reference(clauses, assignment=None):
    assignment = {} if assignment is None else dict(assignment)
    while True:
        remaining, forced = [], None
        for clause in clauses:
            undecided = []
            satisfied = False
            for literal in clause:
                index = abs(literal)
                if index not in assignment:
                    undecided.append(literal)
                elif assignment[index] == (literal > 0):
                    satisfied = True
                    break
            if satisfied:
                continue
            if not undecided:
                return None
            remaining.append(undecided)
            if len(undecided) == 1:
                forced = undecided[0]
        if not remaining:
            return assignment
        if forced is not None:
            assignment[abs(forced)] = forced > 0
            continue
        occurrences = Counter(abs(x) for clause in remaining for x in clause)
        index = max(occurrences, key=occurrences.get)
        for value in (True, False):
            result = solve_reference(clauses, assignment | {index: value})
            if result is not None:
                return result
        return None


def main():
    if len(sys.argv) > 1:
        case = json.loads(sys.argv[1])
        cnf = random_three(case["size"], round(4.3 * case["size"]), case["seed"])
        start = time.perf_counter()
        result = solve_reference(cnf)
        print(json.dumps(dict(status="SAT" if result is not None else "UNSAT",
                              seconds=time.perf_counter() - start)))
        return
    root = Path(__file__).resolve().parent
    report = json.loads((root / "evidence/benchmarks.json").read_text())
    checks = []
    for row in report["cases"]:
        if row["case"]["family"] != "random" or row["status"] == "LIMIT":
            continue
        process = subprocess.run([sys.executable, str(Path(__file__)), json.dumps(row["case"])],
                                 text=True, capture_output=True, timeout=15, check=True)
        answer = json.loads(process.stdout)
        passed = answer["status"] == row["status"]
        checks.append(dict(case=row["case"], prototype=row["status"], reference=answer, passed=passed))
        print("PASS" if passed else "FAIL", row["case"], answer, flush=True)
    (root / "evidence/reference.json").write_text(json.dumps(checks, indent=2) + "\n")
    if not all(case["passed"] for case in checks):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
