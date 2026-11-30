"""Run exact passage/contact folding in calc; Python only manages receipts."""
import json
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CALC = "/Users/amir/.local/bin/calc"
OUT = ROOT / "results" / "period-jumps"
OUT.mkdir(exist_ok=True)


def invoke(name, *args):
    process = subprocess.run(
        [CALC, *args, "--json"], cwd=ROOT, text=True, capture_output=True
    )
    (OUT / f"{name}.json").write_text(process.stdout)
    if process.returncode not in (0, 3):
        raise RuntimeError(process.stdout + process.stderr)
    return json.loads(process.stdout)


runs = invoke(
    "runs", "run", "--source", "models/retained-cycle.maude",
    "--case", "detailed=scenario(detailed,1000)",
    "--case", "folded=scenario(folded,1000)",
    "--case", "billion=scenario(folded,1000000000)",
    "--case", "detailed-at-join=scenario(detailed,7)",
    "--case", "folded-at-join=scenario(folded,7)",
    "--case", "detailed-at-split=scenario(detailed,23)",
    "--case", "folded-at-split=scenario(folded,23)",
    "--transitions", "1100", "--wall-ms", "30000",
    "--output-bytes", "4000000", "--observe", "report",
)
states = {}
for case in runs["cases"]:
    outcome = case["outcome"]
    if outcome["status"] != "no_transition":
        raise RuntimeError(f"Unfinished: {case['id']}: {outcome['status']}")
    states[case["id"]] = outcome["record"]["run_id"]
    print(case["id"], outcome["provenance"]["transitions_committed"],
          case["observation"]["outcome"]["term"]["text"], flush=True)

workspace = ("--workspace", str(ROOT / "models"))
for name, left, right in (
    ("equal-final", "detailed", "folded"),
    ("equal-at-join", "detailed-at-join", "folded-at-join"),
    ("equal-at-split", "detailed-at-split", "folded-at-split"),
):
    result = invoke(name, *workspace, "eval", "--from", states[left],
                    "--apply", "sameWorld", "--arg-from", states[right])
    assert result["status"] == "value" and result["term"]["text"] == "true", result
    print(name, "true", flush=True)

control = invoke("missed-contacts", *workspace, "eval", "--from", states["folded"],
                 "--apply", "missedContacts")
assert control["status"] == "value" and control["term"]["text"] == "false", control
print("missed-contacts agrees:", "false", flush=True)

algebra = invoke(
    "algebra", "eval", "--source", "models/retained-cycle.maude",
    "--case", "identity=jump(initial,0) == initial",
    "--case", "passage=jump(initial,1) == passage(initial)",
    "--case", "separate-return=jump(initial,15) == initial",
    "--case", "joined-return=jump(joined,8) == joined",
    "--case", "large-composition=jump(jump(joined,123456789),876543211) == jump(joined,1000000000)",
    "--case", "relative-phases=cons(1000 rem 3,cons(1000 rem 5,cons(1000 rem 8,nil)))",
)
for case in algebra["cases"]:
    outcome = case["outcome"]
    assert outcome["status"] == "value", outcome
    if case["id"] != "relative-phases":
        assert outcome["term"]["text"] == "true", outcome
    print(case["id"], outcome["term"]["text"], flush=True)
