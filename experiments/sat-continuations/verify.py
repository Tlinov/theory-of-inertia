"""Run the exactness checks, Lean semantic proofs, and native Maude controls."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def source_manifest():
    sources = [*ROOT.glob("*.py"), *ROOT.glob("*.lean"), ROOT / "lean-toolchain", *ROOT.glob("models/*.maude")]
    return {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(sources)}


def main():
    evidence = ROOT / "evidence"
    evidence.mkdir(exist_ok=True)
    stages = []
    before=source_manifest()
    (evidence/"verification.json").unlink(missing_ok=True)
    calc = os.environ.get("CALC_BIN") or shutil.which("calc") or str(Path.home() / ".local/bin/calc")
    commands = [
        ("python-exactness", [sys.executable, "test_solver.py"]),
        ("capacity-exactness", [sys.executable, "test_capacity.py"]),
        ("composition-exactness", [sys.executable, "test_composition.py"]),
        ("cardinality-exactness", [sys.executable, "test_cardinality.py"]),
        ("overlap-exactness", [sys.executable, "test_overlap.py"]),
        ("throat-exactness", [sys.executable, "test_throat.py"]),
        ("lean-proofs", ["lean", "Proof.lean"]),
        ("capacity-proofs", ["lean", "CapacityProof.lean"]),
        ("composition-proofs", ["lean", "CompositionProof.lean"]),
        ("cardinality-proofs", ["lean", "CardinalityProof.lean"]),
        ("overlap-proofs", ["lean", "OverlapProof.lean"]),
        ("maude-controls", [calc, "--workspace", ".", "eval", "--source", "models/prefixes.maude",
                            "--case", "own-return=accepts(cons(a,cons(b,nil)),cons(a,cons(b,nil)))",
                            "--case", "foreign-return=accepts(cons(b,cons(a,nil)),cons(a,cons(b,nil)))",
                            "--case", "other-own-return=accepts(cons(b,cons(a,nil)),cons(b,cons(a,nil)))",
                            "--brief"]),
        ("composition-maude", [calc, "--workspace", ".", "eval", "--source", "models/composition.maude",
                               "--case", "shared=joint(false)",
                               "--case", "shared-other=joint(true)",
                               "--case", "separate=separate(false)", "--brief"]),
        ("cardinality-maude", [calc, "--workspace", ".", "eval", "--source", "models/cardinality.maude",
                               "--case", "four=allowed(4,3,2)",
                               "--case", "five-two=allowed(5,3,2)",
                               "--case", "five-three=allowed(5,3,3)",
                               "--case", "native-four=allTriples(cons(true,cons(true,cons(false,cons(false,nil)))))",
                               "--case", "native-five=allTriples(cons(true,cons(true,cons(false,cons(false,cons(false,nil))))))",
                               "--case", "agreement=agrees(cons(true,cons(true,cons(false,cons(false,cons(false,nil))))))",
                               "--brief"]),
        ("capacity-maude", [calc, "--workspace", ".", "eval", "--source", "models/capacity.maude",
                            "--case", "eliminate-false=projected(false,false)",
                            "--case", "eliminate-true=projected(false,true)",
                            "--case", "three-in-two=" + " or ".join(
                                f"fits({x},{y},{z})" for x in ("false", "true")
                                for y in ("false", "true") for z in ("false", "true")),
                            "--brief"]),
        ("overlap-maude", [calc, "--workspace", ".", "eval", "--source", "models/overlap.maude",
                           "--case", "joint-impossible=joined(0,0,1)",
                           "--case", "independent-wrong=separate(0,0,1)",
                           "--case", "same-total-allowed=joined(1,0,1)",
                           "--case", "same-total-forbidden=joined(2,0,0)",
                           "--case", "exception=exceptedTriple(3,0)",
                           "--case", "other-triple=exceptedTriple(2,1)", "--brief"]),
    ]
    for name, argv in commands:
        result = subprocess.run(argv, cwd=ROOT, capture_output=True, text=True, timeout=60)
        output = result.stdout + result.stderr
        ok = result.returncode == 0
        if name.endswith("-proofs"):
            ok = ok and "sorryAx" not in output
        if (name == "maude-controls" or name.endswith("-maude")) and ok:
            expected = {
                "maude-controls": {"own-return": "true", "foreign-return": "false", "other-own-return": "true"},
                "capacity-maude": {"eliminate-false": "false", "eliminate-true": "true", "three-in-two": "false"},
                "composition-maude": {"shared": "false", "shared-other": "false", "separate": "true"},
                "cardinality-maude": {"four": "true", "five-two": "false", "five-three": "false",
                                       "native-four": "true", "native-five": "false", "agreement": "true"},
                "overlap-maude": {"joint-impossible": "false", "independent-wrong": "true",
                                  "same-total-allowed": "true", "same-total-forbidden": "false",
                                  "exception": "true", "other-triple": "false"},
            }[name]
            response = json.loads(result.stdout)
            cases = response.get("cases", [])
            ok = len(cases) == len(expected) and all(
                case["exit_code"] == 0 and case["outcome"]["status"] == "value" and
                case["outcome"]["preview"]["term"]["text"] == expected[case["id"]]
                for case in cases)
        (evidence / f"{name}.log").write_text(output)
        stages.append(dict(name=name, argv=argv, exit_code=result.returncode, passed=ok))
        print(f"{'PASS' if ok else 'FAIL'} {name}", flush=True)
    after=source_manifest()
    if before!=after:
        raise RuntimeError("SAT sources changed during verification")
    manifest = dict(recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
                    stages=stages, sources=before, sources_after=after)
    (evidence / "verification.json").write_text(json.dumps(manifest, indent=2) + "\n")
    return 0 if all(s["passed"] for s in stages) else 1


if __name__ == "__main__":
    raise SystemExit(main())
