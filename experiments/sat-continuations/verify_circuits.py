"""Independent verification entry point for the symbolic-circuit experiment."""
import datetime
import hashlib
from itertools import product
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
SOURCES = ("circuits.py", "circuit_compiler.py", "circuit_benchmark.py", "circuit_ablations.py", "asymmetric_families.py", "test_circuits.py",
           "sha512_continuations.py", "test_sha512.py", "verify_circuits.py", "CircuitProof.lean", "models/asymmetric.maude",
           "models/circuit-reduction.maude", "cnf.py", "families.py", "reference.py", "lean-toolchain")
CONTROL_SOURCES = ("composition.py", "relations.py", "profiles.py", "overlap.py", "cardinality.py", "test_composition.py")


def main():
    evidence = ROOT/"evidence"
    evidence.mkdir(exist_ok=True)
    calc = os.environ.get("CALC_BIN") or shutil.which("calc") or str(Path.home()/".local/bin/calc")
    agreements = " and ".join(f"agrees({a},{b},{d},{e})" for a in ("false", "true")
                               for b in ("false", "true") for d in ("false", "true") for e in ("false", "true"))
    reductions = [calc, "--workspace", ".", "eval", "--source", "models/circuit-reduction.maude", "--brief"]
    for name, operation, arity in (
        ("context-all-16", "context-agrees", 4),
        ("distribution-all-16", "distribution-agrees", 4),
        ("carry-throat-dual-all-8", "carry-throat-dual", 3),
        ("carry-throat-decouple-all-8", "carry-throat-decouple", 3),
    ):
        term = " and ".join(operation+"("+",".join(bits)+")" for bits in product(("false", "true"), repeat=arity))
        reductions += ["--case", name+"="+term]
    commands = [
        ("circuit-exactness", [sys.executable, "test_circuits.py"]),
        ("sha512-continuations", [sys.executable, "test_sha512.py"]),
        ("circuit-proofs", ["lean", "CircuitProof.lean"]),
        ("circuit-maude", [calc, "--workspace", ".", "eval", "--source", "models/asymmetric.maude",
                           "--case", "accepted=projected(true,false,false,false)",
                           "--case", "same-weight-rejected=projected(false,false,true,false)",
                           "--case", "independent-wrong=separate(false,false,true,false)",
                           "--case", "all-16="+agreements, "--brief"]),
        ("circuit-reductions", reductions),
    ]
    stages = []
    before = {p: hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in (*SOURCES, *CONTROL_SOURCES)}
    for name, argv in commands:
        process = subprocess.run(argv, cwd=ROOT, text=True, capture_output=True, timeout=60)
        output = process.stdout+process.stderr
        passed = process.returncode == 0
        if name == "circuit-proofs":
            passed = passed and "sorryAx" not in output
        if name in ("circuit-maude", "circuit-reductions") and passed:
            expected = (
                {"accepted": "true", "same-weight-rejected": "false", "independent-wrong": "true", "all-16": "true"}
                if name == "circuit-maude"
                else {
                    "context-all-16": "true",
                    "distribution-all-16": "true",
                    "carry-throat-dual-all-8": "true",
                    "carry-throat-decouple-all-8": "true",
                }
            )
            cases = json.loads(process.stdout).get("cases", [])
            passed = len(cases) == len(expected) and all(
                c["exit_code"] == 0 and c["outcome"]["status"] == "value" and
                c["outcome"]["preview"]["term"]["text"] == expected[c["id"]] for c in cases)
        (evidence/f"{name}.log").write_text(output)
        stages.append(dict(name=name, argv=argv, exit_code=process.returncode, passed=passed))
        print("PASS" if passed else "FAIL", name, flush=True)
    after = {p: hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in (*SOURCES, *CONTROL_SOURCES)}
    report = dict(recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(), stages=stages,
                  sources={p: after[p] for p in SOURCES}, control_sources={p: after[p] for p in CONTROL_SOURCES},
                  changed_during_run=[p for p in before if before[p] != after[p]])
    (evidence/"circuit-verification.json").write_text(json.dumps(report, indent=2)+"\n")
    return 0 if all(s["passed"] for s in stages) and not report["changed_during_run"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
