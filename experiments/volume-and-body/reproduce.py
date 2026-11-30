#!/usr/bin/env python3
"""Reproduce the Maude calculations; Python only invokes calc and saves output."""
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
CALC = "/Users/amir/.local/bin/calc"


def run(name, args, expected):
    process = subprocess.run(
        [CALC, "--workspace", str(ROOT / "models"), *args, "--json"],
        cwd=ROOT, capture_output=True, text=True, check=False,
    )
    result = json.loads(process.stdout)
    (ROOT / "results" / name).write_text(process.stdout)
    outcomes = ([case["outcome"] for case in result["cases"]]
                if "cases" in result else [result.get("computation", result)])
    for outcome in outcomes:
        assert outcome["status"] == expected, outcome
        if expected == "limit":
            assert outcome["reason"] == "transitions", outcome
    return result


def main():
    run("volume.json", [
        "run", "--source", "contact-volume.maude",
        "--case", "joined-ring=seed(ring(68))",
        "--case", "three-locked=seed(synchronized)",
        "--case", "sheet=seed(sheet)",
        "--case", "three-free=seed(independent)",
        "--case", "four-contacts=seed(full)",
        "--transitions", "6", "--trace-bytes", "4000000",
        "--output-bytes", "4000000", "--wall-ms", "30000",
        "--observe", "observe",
    ], "limit")
    run("retention-periods.json", [
        "eval", "--source", "retained-cycle.maude",
        "--case", "separate=observe(initial)",
        "--case", "joined=observe(joined)",
        "--case", "split-again=observe(encounter(joined,2,7))",
    ], "value")
    run("retention-run.json", [
        "run", "--source", "retained-cycle.maude", "joined",
        "--transitions", "8", "--trace-bytes", "65536", "--observe", "observe",
    ], "limit")
    run("wave.json", [
        "eval", "--source", "contact-wave.maude",
        "--case", "t0=sample(0)", "--case", "t1=sample(1)",
        "--case", "t2=sample(2)", "--case", "t3=sample(3)",
        "--case", "t4=sample(4)", "--case", "t6=sample(6)",
        "--wall-ms", "30000",
    ], "value")
    subprocess.run([sys.executable, str(ROOT / "observe_results.py")],
                   cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
