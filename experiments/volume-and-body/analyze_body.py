#!/usr/bin/env python3
"""Send recorded observations to native arithmetic; never evolve fields here."""
import concurrent.futures
import hashlib
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
CASES = ("point", "point-larger", "point-linear", "point-fine", "point-tapped",
         "retained", "linear", "larger")


def source(name):
    latest = json.loads((ROOT / "results/body" / (name + "-latest.json")).read_text())
    path = ROOT / "results/body" / latest["file"]
    return path, json.loads(path.read_text())


def analyze(name):
    path, data = source(name)
    computation = data["computation"]
    state = computation["last_state"]["text"]
    fields = re.search(r"world\((\d+), (\d+), (-?\d+), (periodic|linear), (\d+),", state)
    size, stiffness, step, mode, ticks = fields.groups()
    observed = data["observation"]["outcome"]["term"]["text"]
    # This is a read-only export of the stored field, in its existing leaf
    # order. Indexing, gradients, moments and thresholds are computed by Maude.
    cell_texts = re.findall(r"cell\(-?\d+, -?\d+\)", state)
    cells = "".join("cells(" + c + "," for c in cell_texts) + "empty" + ")" * len(cell_texts)
    args = ["/Users/amir/.local/bin/calc", "--workspace", str(ROOT / "models"),
            "eval", "--source", "body-analysis.maude",
            "--case", f"statistics=analyze({observed},{step})",
            "--case", f"field=inspect({size},{cells})",
            "--wall-ms", "30000", "--output-bytes", "4000000", "--json"]
    process = subprocess.run(args, cwd=ROOT, capture_output=True, text=True, check=False)
    result = json.loads(process.stdout)
    out = ROOT / "results/body" / (name + "-analysis.json")
    out.write_text(process.stdout)
    readings = {}
    for case in result["cases"]:
        if case["outcome"]["status"] != "value":
            raise RuntimeError(case)
        readings[case["id"]] = case["outcome"]["term"]["text"]
    receipt = {"case": name, "source_file": str(path.relative_to(ROOT)),
               "source_file_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
               "source_run": computation["record"]["run_id"],
               "source_digest": computation["provenance"]["source_digest"],
               "size": size, "step": step, "mode": mode, "ticks": ticks,
               "readings": readings}
    return receipt


def main():
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        results = list(pool.map(analyze, CASES))
    (ROOT / "results/body/analysis.json").write_text(
        json.dumps(results, ensure_ascii=False, indent=2) + "\n")
    for result in results:
        print(result["case"], result["readings"], flush=True)


if __name__ == "__main__":
    main()
