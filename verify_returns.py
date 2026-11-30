#!/usr/bin/env python3
"""Freeze sources, prove return execution, and measure relational gravitation."""

from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
OUT=ROOT/"checks/evidence/returns"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def manifest():
    paths=list((ROOT/"physics").glob("*.py"))+list((ROOT/"physics").glob("*.json"))
    paths += [p for p in (ROOT/"formal").rglob("*.lean") if ".lake" not in p.parts]
    paths += [ROOT/p for p in ("verify.py","verify_returns.py","physics/requirements.txt",
                               "formal/lakefile.toml","formal/lake-manifest.json",
                               "formal/lean-toolchain","checks/models/mutual-return.maude")]
    return {str(p.relative_to(ROOT)):digest(p) for p in sorted(paths)}


def main():
    before=manifest()
    OUT.mkdir(parents=True,exist_ok=True)
    report_path=OUT/"results.json"
    report_path.unlink(missing_ok=True)
    subprocess.run([sys.executable,str(ROOT/"verify.py")],cwd=ROOT,check=True)
    # Preserve this run's receipt; later independent formal runs can update the
    # root receipt without breaking this evidence package's references.
    formal_receipt=OUT/"formal-results.json"
    shutil.copyfile(ROOT/"checks/evidence/formal-results.json",formal_receipt)
    native=ROOT/"formal/.lake/build/bin/mutual_return"
    native_before=digest(native)
    calc=subprocess.run([str(Path.home()/".local/bin/calc"),"eval","--source",
                         str(ROOT/"checks/models/mutual-return.maude"),
                         "--case","renewal=delay(1/4,8)",
                         "--case","left=clockLeft(12,10,1/100,1/5)",
                         "--case","right=clockRight(12,10,1/100,1/5)","--brief"],
                        cwd=ROOT,text=True,capture_output=True,check=True)
    probes=json.loads(calc.stdout)
    for case,expected in zip(probes["cases"],("21845/16384","49/50","122/125"),strict=True):
        outcome=case["outcome"]
        if outcome["status"]!="value" or outcome["preview"]["term"]["text"]!=expected:
            raise AssertionError("Independent renewal/clock calculation failed")
    (OUT/"maude-probes.json").write_text(json.dumps(probes,indent=2)+"\n")
    subprocess.run([sys.executable,"-m","physics.run_returns"],cwd=ROOT,check=True)
    after=manifest()
    if before!=after or native_before!=digest(native):
        report_path.unlink(missing_ok=True)
        raise RuntimeError("Sources/executor changed during the mutual-return experiment")
    report=json.loads(report_path.read_text())
    if not report["passed"]:
        raise RuntimeError("Mutual-return experiment failed")
    report["source_sha256"]=before
    report["source_manifest_after_execution"]=after
    report["native_executor_sha256"]=native_before
    report["formal_receipt_sha256"]=digest(formal_receipt)
    report["fixed_phase_contact_control"]={"source":"physics/pair.py","sha256":before["physics/pair.py"],
        "results":"checks/evidence/bridges/results.json","scope":"Coherent contact on a fixed metric; unchanged control law"}
    report_path.write_text(json.dumps(report,indent=2)+"\n")
    print("PASS: nested returns, three phases, attraction, clock slowing and clock-gradient acceleration",flush=True)


if __name__=="__main__":
    main()
