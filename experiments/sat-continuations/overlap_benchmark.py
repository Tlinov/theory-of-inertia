"""Measure partial overlaps and missing clauses, including unchanged random controls."""
from dataclasses import asdict
import datetime
import hashlib
import json
from pathlib import Path
import resource
import subprocess
import sys
import time

from cardinality import Family, DefectiveFamily, check_family, check_defective_family
from cnf import evaluate, normalize, variables
from composition import Compiler, WidthLimit
from composition_benchmark import complete_nae
from families import random_three
from reference import solve_reference
from test_cardinality import monotone_family
from test_composition import parity_boundary

ROOT = Path(__file__).resolve().parent


def worker(case):
    start = time.perf_counter()
    family, n = case["family"], case["size"]
    keep = ()
    if family.startswith("overlap"):
        shared = case.get("shared", 4)
        left, right = tuple(range(1, n+1)), tuple(range(n-shared+1, 2*n-shared+1))
        cnf = normalize([*monotone_family(left, 3, True), *monotone_family(right, 3, False)])
        eliminated = right[0]
        if family == "overlap-boundary":
            keep = tuple(v for v in variables(cnf) if v != eliminated)
    elif family == "missing-nae":
        cnf = normalize(c for c in complete_nae(n) if c != (1, 2, 3))
    elif family == "missing-boundary":
        cnf = normalize(c for c in monotone_family(range(1, n+1), 3, False) if c != (-1, -2, -3))
        keep = tuple(range(1, n+1))
    elif family == "parity-without-xor":
        cnf, keep = parity_boundary(n)
    else:
        cnf = random_three(n, round(4.3*n), case.get("seed", 71))
    generated = time.perf_counter()
    compiler = Compiler(max_arity=case.get("max_arity", 16), symbolic_blocks=case["blocks"],
                        max_profile_states=case.get("max_profile_states", 65536),
                        symbolic_xor=family != "parity-without-xor")
    compiled_at = None
    checked_boundaries = 0
    try:
        compiled = compiler.compile(cnf, keep=keep)
        compiled_at = time.perf_counter()
        assert all(check_family(cnf, f) for f in compiler.families)
        assert all(check_defective_family(cnf, f) for f in compiler.defective_families)
        if keep:
            status = "COMPILED"
            states = []
            if family == "overlap-boundary":
                sides = set(left)-set(right)
                intersection = sorted(set(left)&set(right)-{eliminated})
                for shared_weight in range(len(intersection)+1):
                    for lost in (0, 1):
                        state = {v: v in sides or v in intersection[:shared_weight] for v in keep}
                        if lost:
                            state[left[0]] = False
                        expected = any(sum(state.get(v, bit) for v in left) >= n-2 and
                                       sum(state.get(v, bit) for v in right) <= 2 for bit in (False, True))
                        states.append((state, expected))
            elif family == "missing-boundary":
                for weight in (0, 1, 2, 3, 4, n):
                    state = {v: v <= weight for v in keep}
                    states.append((state, weight <= 3))
                state = {v: v in (1, 2, 4) for v in keep}
                states.append((state, False))
            else:
                for weight in (0, 1, 2, 3, n-1, n):
                    states.append(({v: v <= weight for v in keep}, bool(weight % 2)))
            for boundary, expected in states:
                assert compiled.accepts(boundary) == expected
                assert (compiled.extend(boundary) is not None) == expected
                checked_boundaries += 1
        else:
            model = compiled.extend({})
            status = "SAT" if model is not None else "UNSAT"
            if family == "overlap-decision":
                assert (model is not None) == (shared <= 4)
            elif family == "missing-nae":
                assert (model is not None) == (n == 5)
        result = dict(status=status, stats=compiled.stats)
    except WidthLimit as limit:
        result = dict(status="WIDTH_LIMIT", required_arity=limit.width, stats=compiler.stats)
    checked_at = time.perf_counter()
    if family == "random" and result["status"] != "WIDTH_LIMIT":
        assert (solve_reference(cnf) is not None) == (result["status"] == "SAT")
        result["independent_reference_checked"] = True
    finished = time.perf_counter()
    result.update(variables=len(variables(cnf)), clauses=len(cnf), boundary_variables=len(keep),
                  checked_boundaries=checked_boundaries, generation_seconds=generated-start,
                  compile_seconds=(compiled_at or checked_at)-generated,
                  witness_check_seconds=checked_at-(compiled_at or checked_at),
                  reference_seconds=finished-checked_at, total_seconds=finished-start,
                  peak_rss_bytes=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * (1 if sys.platform == "darwin" else 1024),
                  cnf_sha256=hashlib.sha256(repr(cnf).encode()).hexdigest())
    print(json.dumps(result))


def save_certificate():
    cnf = normalize(c for c in complete_nae(5) if c != (1, 2, 3))
    compiler = Compiler(max_arity=3)
    compiled = compiler.compile(cnf)
    path = ROOT/"evidence/overlap-certificate.json"
    path.write_text(json.dumps(dict(cnf=cnf, assignment=compiled.extend({}),
                                   complete=[asdict(f) for f in compiler.families],
                                   defective=[asdict(f) for f in compiler.defective_families]), indent=2)+"\n")
    saved = json.loads(path.read_text())
    formula = tuple(tuple(c) for c in saved["cnf"])
    complete = [Family(tuple(f["owners"]), f["width"], f["positive"], tuple(map(tuple, f["clauses"])))
                for f in saved["complete"]]
    defective = [DefectiveFamily(tuple(f["owners"]), f["width"], f["positive"],
                                tuple(map(tuple, f["clauses"])), tuple(map(tuple, f["missing"])))
                 for f in saved["defective"]]
    assert all(check_family(formula, f) for f in complete)
    assert all(check_defective_family(formula, f) for f in defective)
    assert {c for f in [*complete, *defective] for c in f.clauses} == set(formula)
    assert evaluate(formula, {int(v): value for v, value in saved["assignment"].items()})


def main():
    if len(sys.argv) == 2:
        worker(json.loads(sys.argv[1]))
        return
    cases = [dict(family="overlap-boundary", size=n, blocks=enabled)
             for n in (8, 12, 30, 80) for enabled in (False, True)]
    cases += [dict(family="overlap-decision", size=n, blocks=True) for n in (30, 80)]
    cases += [dict(family="overlap-decision", size=30, shared=5, blocks=enabled) for enabled in (False, True)]
    cases += [dict(family="missing-nae", size=n, blocks=enabled)
              for n in (5, 20, 80) for enabled in (False, True)]
    cases += [dict(family="missing-boundary", size=n, blocks=enabled)
              for n in (20, 80) for enabled in (False, True)]
    cases += [dict(family="parity-without-xor", size=30, blocks=enabled, max_arity=3)
              for enabled in (False, True)]
    cases += [dict(family="random", size=n, blocks=enabled, max_arity=16, max_profile_states=32768)
              for n in (14, 18, 22) for enabled in (False, True)]
    cases += [dict(family="random", size=22, blocks=enabled, max_arity=17)
              for enabled in (False, True)]
    rows = []
    for case in cases:
        try:
            process = subprocess.run([sys.executable, str(Path(__file__)), json.dumps(case)], cwd=ROOT,
                                     capture_output=True, text=True, timeout=15, check=True)
            result = json.loads(process.stdout)
        except subprocess.TimeoutExpired:
            result = dict(status="TIME_LIMIT", timeout_seconds=15)
        rows.append(dict(case=case, **result))
        stats = result.get("stats", {})
        print(case, result["status"], round(result.get("total_seconds", 15), 5),
              "bit-rows", stats.get("evaluated_rows"), "count-rows", stats.get("profile_evaluated_rows"), flush=True)
    sources = [*ROOT.glob("*.py"), *ROOT.glob("*.lean"), ROOT/"lean-toolchain", *ROOT.glob("models/*.maude")]
    report = dict(recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(), cases=rows,
                  timeout_seconds=15,
                  sources={str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(sources)})
    (ROOT/"evidence/overlap-benchmarks.json").write_text(json.dumps(report, indent=2)+"\n")
    save_certificate()


if __name__ == "__main__":
    main()
