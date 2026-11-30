"""Reproducible circuit/table controls and a portable asymmetric projection example."""
import datetime
from functools import lru_cache
import hashlib
from itertools import product
import json
from pathlib import Path
import random
import resource
import subprocess
import sys
import time

from asymmetric_families import coordinate_symmetries, relation, shared_pivot
from circuit_compiler import CircuitCompiler
from circuits import CircuitLimit
from cnf import evaluate, normalize, variables
from families import random_three
from reference import solve_reference
from verify_circuits import SOURCES, CONTROL_SOURCES

ROOT = Path(__file__).resolve().parent


def fingerprints():
    return {p: hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in (*SOURCES, *CONTROL_SOURCES)}


def worker(case):
    if case["engine"] == "table":
        from composition import Compiler, WidthLimit
    started = time.perf_counter()
    keep, order = (), None
    if case["family"] == "random":
        cnf = random_three(case["size"], round(4.3*case["size"]), case.get("seed", 71))
    else:
        cnf, keep, _ = shared_pivot(case["size"])
        if case["family"] == "successive":
            keep = keep[::3]
            order = (1, *sorted(set(variables(cnf))-set(keep)-{1}))
    prepared = time.perf_counter()
    if "order" in case:
        order = case["order"]
    if case["engine"] == "circuit":
        options = dict(case.get("options", {}))
        options.setdefault("max_nodes", case.get("max_nodes", 100000))
        compiler = CircuitCompiler(**options)
        limit_type = CircuitLimit
    else:
        compiler = Compiler(max_arity=case.get("max_arity", 17), symbolic_blocks=False)
        limit_type = WidthLimit
    try:
        compiled = compiler.compile(cnf, keep=keep, order=order)
        compiled_at = time.perf_counter()
        if keep:
            status, checks = "COMPILED", 0
            states = [dict.fromkeys(keep, False), dict.fromkeys(keep, True)]
            if case["family"] == "successive" and len(keep) <= 5:
                states = [dict(zip(keep, bits)) for bits in product((False, True), repeat=len(keep))]
            else:
                for seed in range(24):
                    rng = random.Random(seed)
                    states.append({v: bool(rng.randrange(2)) for v in keep})
            for state in states:
                expected = (any(evaluate(cnf, {**state, 1: bit}) for bit in (False, True))
                            if case["family"] == "boundary" else solve_reference(cnf, state) is not None)
                assert compiled.accepts(state) == expected
                assert (compiled.extend(state) is not None) == expected
                checks += 1
        else:
            model = compiled.extend({})
            status, checks = ("SAT" if model is not None else "UNSAT"), 0
        checked_at = time.perf_counter()
        result = dict(status=status, stats=compiled.stats, checked_boundaries=checks,
                      compile_seconds=compiled_at-prepared, check_seconds=checked_at-compiled_at)
        if not keep:
            expected = solve_reference(cnf)
            assert (expected is not None) == (status == "SAT")
            result["independent_reference_checked"] = True
    except limit_type as limit:
        checked_at = time.perf_counter()
        if case["engine"] == "circuit":
            result = dict(status="CIRCUIT_LIMIT", resource=limit.resource, required=limit.required,
                          allowed=limit.allowed, stats=compiler.graph.snapshot())
            result["stats"]["maximum_bucket_variables"] = compiler.maximum_width
        else:
            result = dict(status="WIDTH_LIMIT", required=limit.width, allowed=limit.limit, stats=compiler.stats)
        result.update(compile_seconds=checked_at-prepared, check_seconds=0)
    finished = time.perf_counter()
    if case["engine"] == "circuit" and case.get("trace", False):
        result["trace"] = compiler.trace
    digest = hashlib.sha256(repr(cnf).encode()).hexdigest()
    result.update(variables=len(variables(cnf)), clauses=len(cnf), boundary_variables=len(keep),
                  generation_seconds=prepared-started, reference_seconds=finished-checked_at,
                  total_seconds=finished-started, cnf_sha256=digest,
                  peak_rss_bytes=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss*(1 if sys.platform == "darwin" else 1024))
    print(json.dumps(result))


def save_and_check_example():
    cnf = normalize([*relation(1, 2, 3), *relation(3, 4, 5)])
    compiled = CircuitCompiler().compile(cnf, keep=(1, 2, 4, 5))
    graph = compiled.graph
    data = dict(cnf=cnf, keep=compiled.keep, root=compiled.root, witnesses=compiled.witnesses,
                coordinate_symmetries=coordinate_symmetries(), stats=compiled.stats,
                gates={str(i): dict(kind=g.kind, data=g.data) for i, g in enumerate(graph.gates) if i})
    path = ROOT/"evidence/circuit-example.json"
    path.write_text(json.dumps(data, indent=2)+"\n")
    saved = json.loads(path.read_text())
    gates = {int(i): g for i, g in saved["gates"].items()}
    for index, gate in gates.items():
        assert gate["kind"] in ("variable", "and")
        if gate["kind"] == "and":
            assert all(0 <= edge//2 < index for edge in gate["data"])

    def portable_read(edge, assignment):
        @lru_cache(None)
        def read(ref):
            if ref < 2:
                return bool(ref)
            gate = gates[ref//2]
            if gate["kind"] == "variable":
                value = assignment[gate["data"]]
            else:
                value = all(read(child) for child in gate["data"])
            return not value if ref % 2 else value
        return read(edge)

    for bits in product((False, True), repeat=4):
        state = dict(zip(saved["keep"], bits))
        accepted = portable_read(saved["root"], state)
        expected = any(all(any(({**state, 3: bit})[abs(lit)] == (lit > 0) for lit in clause)
                           for clause in saved["cnf"]) for bit in (False, True))
        assert accepted == expected
        if accepted:
            for owner, choice in reversed(saved["witnesses"]):
                state[owner] = portable_read(choice, state)
            assert all(any(state[abs(lit)] == (lit > 0) for lit in clause) for clause in saved["cnf"])


def main():
    if len(sys.argv) == 2:
        worker(json.loads(sys.argv[1]))
        return
    assert coordinate_symmetries() == ((0, 1, 2),)
    before = fingerprints()
    cases = [dict(family="boundary", size=n, engine=engine)
             for n in (10, 100, 1000) for engine in ("table", "circuit")]
    cases += [dict(family="successive", size=n, engine="circuit") for n in (12, 30)]
    cases += [dict(family="random", size=n, engine=engine)
              for n in (14, 18, 22, 26, 30, 40, 50, 60) for engine in ("table", "circuit")]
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
              "nodes", stats.get("allocated_nodes"), "rows", stats.get("evaluated_rows"), flush=True)
    save_and_check_example()
    after = fingerprints()
    report = dict(recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(), cases=rows,
                  coordinate_symmetries=coordinate_symmetries(), timeout_seconds=15,
                  sources={p: after[p] for p in SOURCES}, control_sources={p: after[p] for p in CONTROL_SOURCES},
                  changed_during_run=[p for p in before if before[p] != after[p]])
    (ROOT/"evidence/circuit-benchmarks.json").write_text(json.dumps(report, indent=2)+"\n")
    if report["changed_during_run"]:
        raise RuntimeError("Sources changed during measurement: " + repr(report["changed_during_run"]))


if __name__ == "__main__":
    main()
