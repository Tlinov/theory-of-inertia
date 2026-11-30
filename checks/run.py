#!/usr/bin/env python3
"""Execute Maude examples through calc and check their returned native terms."""

import datetime
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
CASES = [
    ("clock", "split(5, 16, 7)", "clock(3, 0)"),
    ("relay", "relay(a, cell(b, cell(a, cell(a, nil))))",
     "flow(cell(a, cell(b, cell(a, nil))), a)"),
    ("relay-conservation",
     "total(relay(a, cell(b, cell(a, cell(a, nil))))) == 3", "true"),
    ("fold-38", "steps(cycle(2, 0), 38) == folded(cycle(2, 0), 38)", "true"),
    ("fold-billion", "folded(cycle(2, 0), 1000000000)", "cycle(2, 3000000000)"),
    ("impact-partition",
     "steps(hit(steps(cycle(2, 0), 7)), 31) == folded(hit(folded(cycle(2, 0), 7)), 31)",
     "true"),
    ("impact-cannot-skip",
     "steps(hit(steps(cycle(2, 0), 7)), 31) == folded(cycle(2, 0), 38)", "false"),
    ("hidden-observation-returns",
     "visible(hiddenSteps(hidden(0, a), 2)) == visible(hidden(0, a))", "true"),
    ("hidden-continuation-differs",
     "visible(hiddenTick(hiddenSteps(hidden(0, a), 2))) == visible(hiddenTick(hidden(0, a)))",
     "false"),
    ("crt-zero-phase", "meeting(31, 0, 37, 0, 1, 1147)", "at(1147)"),
    ("crt-one-phase", "meeting(31, 30, 37, 36, 1, 1147)", "at(1146)"),
    ("crt-incompatible", "meeting(6, 1, 8, 2, 0, 24)", "absent"),
    ("impulse-positive", "energyChange(1, 1, 1)", "3/2"),
    ("impulse-zero", "energyChange(0, 1, 1)", "1/2"),
    ("impulse-negative", "energyChange(-1, 1, 1)", "-1/2"),
    ("nested-decimal-scale", "leading(10 ^ 18)", "1"),
    ("pair-cardinality", "cardinality(3)", "256"),
]


def main():
    calc = os.environ.get("CALC_BIN") or shutil.which("calc")
    if not calc:
        fallback = Path.home() / ".local/bin/calc"
        calc = str(fallback) if fallback.is_file() else None
    if not calc:
        raise SystemExit("calc is required; install it or set CALC_BIN")
    argv = [calc, "--workspace", str(ROOT), "eval", "--source", "models/core.maude"]
    for name, term, _ in CASES:
        argv += ["--case", f"{name}={term}"]
    argv += ["--save-dir", "experiments", "--brief"]
    result = subprocess.run(argv, text=True, capture_output=True, timeout=120)
    try:
        response = json.loads(result.stdout)
    except json.JSONDecodeError:
        raise SystemExit(result.stderr or result.stdout or "calc returned no JSON")
    returned = {case["id"]: case for case in response.get("cases", [])}
    checks = []
    for name, term, expected in CASES:
        case = returned.get(name, {})
        outcome = case.get("outcome", {})
        value = outcome.get("preview", {}).get("term", {})
        actual = value.get("text")
        ok = (case.get("exit_code") == 0 and outcome.get("status") == "value"
              and value.get("truncated") is False and actual == expected)
        checks.append({"id": name, "input": term, "expected": expected,
                       "actual": actual, "passed": ok})
        print(f"{'PASS' if ok else 'FAIL'} {name}: {actual}")
    receipt = {
        "recorded_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "scope": "17 concrete Maude evaluations; universal statements are proved in the document",
        "model_sha256": hashlib.sha256((ROOT / "models/core.maude").read_bytes()).hexdigest(),
        "argv": argv,
        "process_exit_code": result.returncode,
        "checks": checks,
        "calc_response": response,
        "stderr": result.stderr,
    }
    (ROOT / "evidence").mkdir(exist_ok=True)
    (ROOT / "evidence/calc-results.json").write_text(
        json.dumps(receipt, ensure_ascii=False, indent=2) + "\n")
    return 0 if result.returncode == 0 and all(c["passed"] for c in checks) else 1


if __name__ == "__main__":
    sys.exit(main())
