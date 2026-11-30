"""Cross-check the executable against calc, interventions and saved branches."""
import argparse
import json
import re
import statistics
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "results" / "continuation"
CALC = "/Users/amir/.local/bin/calc"
SEED = "prepare(5,128,52428,periodic,addMomentum(build(0,125,5,0),center(5),1887437))"


def native(name, *args):
    result = subprocess.run([str(ROOT / "runtime/body"), *args], cwd=ROOT,
                            text=True, capture_output=True, check=True)
    (OUT / f"{name}.json").write_text(result.stdout)
    return json.loads(result.stdout)


def calc(name, term):
    result = subprocess.run(
        [CALC, "--workspace", str(ROOT / "models"), "eval", "--model", "body-quotient",
         term, "--wall-ms", "120000", "--output-bytes", "16000000", "--json"],
        cwd=ROOT, text=True, capture_output=True, check=True,
    )
    data = json.loads(result.stdout)
    assert data["status"] == "value", data
    (OUT / f"{name}.json").write_text(result.stdout)
    return data


def recorded_cells(path):
    data = json.loads(path.read_text())
    outcome = data.get("computation", data)
    term = outcome.get("term", outcome.get("last_state", {}))["text"]
    return [[int(a), int(b)] for a, b in re.findall(r"cell\((-?\d+), (-?\d+)\)", term)]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--refresh-calc", action="store_true",
                        help="recompute the long independent calc references")
    args = parser.parse_args()
    OUT.mkdir(exist_ok=True)
    subprocess.run(["clang++", "-std=c++20", "-O3", "-Wall", "-Wextra", "-Werror",
                    "runtime/main.cpp", "-o", "runtime/body"], cwd=ROOT, check=True)
    if args.refresh_calc or not (OUT / "dense-4000-complete.json").exists():
        calc("dense-4000-complete", f"denseMany({SEED},4000)")
    tapped_reference = ROOT / "results/body/point-tapped-003.json"
    if args.refresh_calc or not tapped_reference.exists():
        calc("dense-hit-4000", f"denseMany(hitDense(denseMany({SEED},2000),63,209715),2000)")
        tapped_reference = OUT / "dense-hit-4000.json"

    base = native("native-base", "--target", "4000", "--target", "173", "--target", "4000",
                  "--dense-check", "--dump", "--save", str(OUT / "base.memory"))["queries"]
    assert base[0]["full"] == recorded_cells(OUT / "dense-4000-complete.json")
    assert base[0]["groups"] == 10 and base[0]["period"] == 0
    assert base[1]["new_steps"] == base[2]["new_steps"] == 0
    hit = native("native-hit", "--load", str(OUT / "base.memory"), "--tap", "2000:63:209715",
                 "--target", "4000", "--target", "2001", "--target", "1999", "--dump",
                 "--save", str(OUT / "hit.memory"))["queries"]
    assert hit[0]["full"] == recorded_cells(tapped_reference)
    assert hit[0]["full"] != base[0]["full"] and hit[0]["groups"] == 45
    assert hit[0]["new_steps"] == 2000
    loaded = native("native-reloaded", "--load", str(OUT / "hit.memory"),
                    "--target", "4000", "--target", "1999", "--dump")["queries"]
    assert loaded[0]["full"] == hit[0]["full"] and loaded[1]["full"] == hit[2]["full"]
    assert all(q["new_steps"] == 0 for q in loaded)
    native("native-hit-dense", "--target", "4000", "--tap", "2000:63:209715", "--dense-check")

    # These different inputs check geometry, signed rounding and event order.
    cases = [
        ("side-seven", ["--size", "7", "--target", "60"],
         "denseMany(prepare(7,128,52428,periodic,addMomentum(build(0,343,7,0),center(7),1887437)),60)"),
        ("negative-step", ["--step", "-52428", "--target", "60"],
         "denseMany(prepare(5,128,-52428,periodic,addMomentum(build(0,125,5,0),center(5),1887437)),60)"),
        ("linear-law", ["--linear", "--target", "60"],
         "denseMany(prepare(5,128,52428,linear,addMomentum(build(0,125,5,0),center(5),1887437)),60)"),
        ("two-impacts", ["--target", "200", "--tap", "0:17:-12345", "--tap", "137:94:24371", "--tap", "137:63:31927"],
         f"denseMany(hitDense(hitDense(denseMany(hitDense({SEED},17,-12345),137),94,24371),63,31927),63)"),
    ]
    for name, options, expression in cases:
        calc(f"calc-{name}", expression)
        observed = native(f"native-{name}", *options, "--dense-check", "--dump")["queries"][0]
        assert observed["full"] == recorded_cells(OUT / f"calc-{name}.json"), name

    billion = native("native-billion", "--uniform", "--momentum", "20", "--target", "1000000000",
                     "--target", "1000000123", "--dump", "--save", str(OUT / "periodic.memory"))["queries"]
    assert billion[0]["period"] == 122 and billion[0]["new_steps"] == 122
    assert billion[1]["new_steps"] == 0
    calc("calc-return-period", "samePhysical(denseMany(prepare(5,128,52428,periodic,uniform(125,cell(0,20))),122),prepare(5,128,52428,periodic,uniform(125,cell(0,20))))")
    assert json.loads((OUT / "calc-return-period.json").read_text())["term"]["text"] == "true"
    calc("calc-billion-remainder", "denseMany(prepare(5,128,52428,periodic,uniform(125,cell(0,20))),1000000000 rem 122)")
    assert billion[0]["full"] == recorded_cells(OUT / "calc-billion-remainder.json")
    periodic_loaded = native("native-periodic-reloaded", "--load", str(OUT / "periodic.memory"),
                             "--target", "1000000000", "--dump")["queries"][0]
    assert periodic_loaded["new_steps"] == 0 and periodic_loaded["full"] == billion[0]["full"]
    interrupted = native("native-billion-impact", "--uniform", "--momentum", "20",
                         "--tap", "1000000000:63:209715", "--target", "1000000200", "--dump")["queries"][0]
    calc("calc-billion-impact", "denseMany(hitDense(denseMany(prepare(5,128,52428,periodic,uniform(125,cell(0,20))),1000000000 rem 122),63,209715),200)")
    assert interrupted["full"] == recorded_cells(OUT / "calc-billion-impact.json")
    assert interrupted["new_steps"] == 322 and interrupted["period"] == 0
    failed = subprocess.run([str(ROOT / "runtime/body"), "--target", "1000", "--max-new-steps", "2"],
                            cwd=ROOT, text=True, capture_output=True)
    assert failed.returncode != 0 and not failed.stdout and "budget exhausted" in failed.stderr
    bad_past = subprocess.run([str(ROOT / "runtime/body"), "--load", str(OUT / "hit.memory"),
                              "--tap", "1000:63:12", "--target", "4000"],
                             cwd=ROOT, text=True, capture_output=True)
    assert bad_past.returncode != 0 and not bad_past.stdout and "earlier continuation" in bad_past.stderr

    runs = [native(f"timing-{i}", "--target", "4000", "--target", "4000", "--dense-check")["queries"]
            for i in range(5)]
    summary = {
        "verified": True,
        "checks": ["full-field calc agreement", "new geometry and signed laws", "ordered impacts",
                   "old future invalidation", "past retained across impact", "save/load",
                   "complete-period skip", "impact after a billion-tick skip", "bounded first-time calculation"],
        "sites": 125, "groups_before": 10, "groups_after_hit": 45,
        "new_group_updates_4000": base[0]["new_group_updates"],
        "exact_return_found_in_localized_body": False,
        "control_period": 122,
        "median_first_4000_ms": statistics.median(q[0]["ms"] for q in runs),
        "median_dense_4000_ms": statistics.median(q[0]["dense_ms"] for q in runs),
        "median_retained_read_ms": statistics.median(q[1]["ms"] for q in runs),
        "base_retained_payload_bytes": base[0]["retained_payload_bytes"],
    }
    (OUT / "verification.json").write_text(json.dumps(summary, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps(summary, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
