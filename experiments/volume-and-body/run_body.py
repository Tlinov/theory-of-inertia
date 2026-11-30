#!/usr/bin/env python3
"""Checkpoint native calc runs. The host performs no field arithmetic."""
import argparse
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
CALC = "/Users/amir/.local/bin/calc"


def call(name, args):
    process = subprocess.run(
        [CALC, "--workspace", str(ROOT / "models"), *args, "--json"],
        cwd=ROOT, text=True, capture_output=True, check=False,
    )
    target = ROOT / "results" / "body" / (name + ".json")
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(process.stdout)
    try:
        result = json.loads(process.stdout)
    except json.JSONDecodeError:
        raise RuntimeError(process.stderr)
    outcome = result.get("computation", result)
    if outcome["status"] not in ("value", "limit"):
        raise RuntimeError(outcome)
    if outcome.get("record", {}).get("status") != "saved":
        raise RuntimeError(outcome)
    return result, outcome


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("name")
    parser.add_argument("--size", type=int, default=7)
    parser.add_argument("--mode", choices=("periodic", "linear"), default="periodic")
    parser.add_argument("--step", type=int, default=52428)
    parser.add_argument("--target", type=int, default=4000)
    parser.add_argument("--from-run")
    parser.add_argument("--tap", type=int)
    parser.add_argument("--point", action="store_true")
    args = parser.parse_args()
    current = args.from_run
    chunk = 0
    physical_steps = 0
    if args.tap is not None:
        assert current is not None
        _, transformed = call(args.name + "-tap", [
            "eval", "--from", current, "--apply", "tap", "--arg", str(args.tap),
            "--output-bytes", "64000000", "--wall-ms", "30000",
        ])
        current = transformed["record"]["run_id"]
    while True:
        if current is None:
            initial = f"start({args.size},128,{args.step},{args.mode},2097152)"
            if args.point:
                initial = (f"prepare({args.size},128,{args.step},{args.mode},"
                           f"addMomentum(build(0,{args.size} * {args.size} * {args.size},"
                           f"{args.size},0),center({args.size}),1887437))")
            input_args = ["--source", "localized-body.maude",
                          f"batch(50,{initial})"]
        else:
            input_args = ["--from", current]
        result, outcome = call(f"{args.name}-{chunk:03}", [
            "run", *input_args, "--transitions", str(min(10,max(1,(args.target - physical_steps + 49)//50))), "--wall-ms", "30000",
            "--output-bytes", "64000000", "--observe", "report",
        ])
        observed = result.get("observation", {}).get("outcome", {})
        if observed.get("status") != "value":
            raise RuntimeError(result.get("observation"))
        term = observed["term"]["text"]
        physical_steps = int(re.match(r"summary\((\d+),", term).group(1))
        current = outcome["record"]["run_id"]
        print(args.name, "step", physical_steps, "receipt", current, flush=True)
        (ROOT / "results" / "body" / (args.name + "-latest.json")).write_text(
            json.dumps({"run_id": current, "steps": physical_steps,
                        "file": f"{args.name}-{chunk:03}.json"}, indent=2) + "\n"
        )
        if physical_steps >= args.target:
            break
        if outcome["provenance"]["transitions_committed"] == 0:
            raise RuntimeError("No batch committed within the budget")
        chunk += 1


if __name__ == "__main__":
    main()
