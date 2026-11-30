#!/usr/bin/env python3
"""Read saved native states through calc. No model arithmetic runs here."""
import concurrent.futures
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent
CALC = "/Users/amir/.local/bin/calc"


def read(name):
    return json.loads((ROOT / "results" / name).read_text())


def execute(job):
    name, args = job
    process = subprocess.run(
        [CALC, "--workspace", str(ROOT / "models"), *args, "--json"],
        cwd=ROOT, capture_output=True, text=True, check=False,
    )
    outcome = json.loads(process.stdout)
    (ROOT / "results" / (name + ".json")).write_text(
        json.dumps(outcome, ensure_ascii=False, indent=2) + "\n"
    )
    if process.returncode != 0 or outcome.get("status") != "value":
        raise RuntimeError((name, process.returncode, outcome))
    return {"name": name, "term": outcome["term"]["text"],
            "run_id": outcome["record"]["run_id"]}


def main():
    jobs = []
    for case in read("volume.json")["cases"]:
        out = case["outcome"]
        assert out["status"] == "limit" and out["reason"] == "transitions"
        assert out["provenance"]["transitions_committed"] == 6
        run = out["record"]["run_id"]
        for layer in range(1, 7):
            jobs.append((f'{case["id"]}-layer-{layer}', [
                "eval", "--from", f"{run}/trace/{layer}", "--apply", "observe",
                "--output-bytes", "4000000", "--wall-ms", "30000",
            ]))
        if case["id"] == "four-contacts":
            jobs.append(("contact-stock-conserved", [
                "eval", "--from", run, "--apply", "auditStock",
                "--output-bytes", "4000000", "--wall-ms", "30000",
            ]))
    run = read("retention-run.json")["computation"]["record"]["run_id"]
    for tick in range(1, 9):
        jobs.append((f"full-return-after-{tick}", [
            "eval", "--from", f"{run}/trace/{tick}", "--apply", "same",
            "--arg-from", f"{run}/trace/0",
        ]))
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        observations = list(pool.map(execute, jobs))
    (ROOT / "results" / "observations.json").write_text(
        json.dumps(observations, ensure_ascii=False, indent=2) + "\n"
    )
    for result in observations:
        print(result["name"], result["term"])
    for case in read("wave.json")["cases"]:
        assert case["outcome"]["status"] == "value"
        print(case["id"], case["outcome"]["term"]["text"])


if __name__ == "__main__":
    main()
