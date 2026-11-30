"""Compare context substitution, subsumption and distribution on identical CNFs."""
import datetime
import json
from pathlib import Path
import subprocess
import sys

from circuit_benchmark import fingerprints, worker, ROOT
from cnf import variables
from families import random_three
from verify_circuits import SOURCES, CONTROL_SOURCES

MODES = {
    "baseline": dict(deep_context=False, subsumption=False, distribution_limit=0),
    "context": dict(deep_context=True, subsumption=False, distribution_limit=0),
    "subsumption": dict(deep_context=False, subsumption=True, distribution_limit=0),
    "context_subsumption": dict(deep_context=True, subsumption=True, distribution_limit=0),
    "distribution64": dict(deep_context=False, subsumption=False, distribution_limit=64),
    "context_subsumption_distribution64": dict(deep_context=True, subsumption=True, distribution_limit=64),
}


def measure(size, mode, *, seed=71, order=None, max_nodes=100000):
    case = dict(family="random", size=size, seed=seed, engine="circuit", mode=mode,
                options=MODES[mode], trace=True, max_nodes=max_nodes,
                ordering="adaptive" if order is None else "fixed_baseline")
    if order is not None:
        case["order"] = order
    try:
        process = subprocess.run([sys.executable, "-B", str(Path(__file__)), json.dumps(case)],
                                 cwd=ROOT, text=True, capture_output=True, check=True, timeout=15)
        result = json.loads(process.stdout)
    except subprocess.TimeoutExpired:
        result = dict(status="TIME_LIMIT", timeout_seconds=15)
    row = dict(case=case, **result)
    stats = row.get("stats", {})
    print(size, seed, mode, case["ordering"], row["status"], stats.get("allocated_nodes"),
          round(row.get("compile_seconds", 15), 4), flush=True)
    return row


def main():
    if len(sys.argv) == 2:
        worker(json.loads(sys.argv[1]))
        return
    before = fingerprints()
    rows, baseline = [], {}
    for n in (26, 30, 40, 50):
        for mode in MODES:
            row = measure(n, mode)
            rows.append(row)
            if mode == "baseline":
                baseline[n] = row
        prefix = [step["variable"] for step in baseline[n]["trace"]]
        scope = variables(random_three(n, round(4.3*n), 71))
        order = prefix+sorted(set(scope)-set(prefix))
        for mode in ("context", "subsumption", "context_subsumption"):
            rows.append(measure(n, mode, order=order))
    for mode in ("baseline", "context_subsumption"):
        rows.append(measure(60, mode))
    # A separate panel probes sensitivity to the input, not just seed 71.
    for seed in range(10):
        for mode in ("baseline", "context_subsumption"):
            rows.append(measure(50, mode, seed=seed))
    rows.append(measure(50, "context", max_nodes=200000))
    expected_baseline_nodes = {26: 2638, 30: 7215, 40: 62479, 50: 100000}
    for n, expected in expected_baseline_nodes.items():
        assert baseline[n]["stats"]["allocated_nodes"] == expected
    input_hashes = {}
    for row in rows:
        if "cnf_sha256" in row:
            key = row["case"]["size"], row["case"]["seed"]
            input_hashes.setdefault(key, set()).add(row["cnf_sha256"])
    assert all(len(hashes) == 1 for hashes in input_hashes.values())
    after = fingerprints()
    report = dict(recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(), cases=rows,
                  expected_baseline_nodes=expected_baseline_nodes, identical_inputs_verified=True,
                  timeout_seconds=15, sources={p: after[p] for p in SOURCES},
                  control_sources={p: after[p] for p in CONTROL_SOURCES},
                  changed_during_run=[p for p in before if before[p] != after[p]])
    (ROOT/"evidence/circuit-ablations.json").write_text(json.dumps(report, indent=2)+"\n")
    if report["changed_during_run"]:
        raise RuntimeError("Sources changed during ablations: " + repr(report["changed_during_run"]))


if __name__ == "__main__":
    main()
