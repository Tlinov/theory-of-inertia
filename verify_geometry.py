#!/usr/bin/env python3
"""Freeze sources, audit Lean, replay exact returns and measure local geometry."""

from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
OUT=ROOT/"checks/evidence/geometry"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def manifest():
    paths=list((ROOT/"physics").glob("*.py"))+list((ROOT/"physics").glob("*.json"))
    paths += [p for p in (ROOT/"formal").rglob("*.lean") if ".lake" not in p.parts]
    paths += [ROOT/p for p in ("verify.py","verify_geometry.py","physics/requirements.txt",
                               "formal/lakefile.toml","formal/lake-manifest.json",
                               "formal/lean-toolchain","checks/models/return-wave.maude")]
    return {str(p.relative_to(ROOT)):digest(p) for p in sorted(paths)}


def main():
    before=manifest()
    OUT.mkdir(parents=True,exist_ok=True)
    report_path=OUT/"results.json"
    report_path.unlink(missing_ok=True)
    subprocess.run([sys.executable,str(ROOT/"verify.py")],cwd=ROOT,check=True)
    receipt=OUT/"formal-results.json"
    shutil.copyfile(ROOT/"checks/evidence/formal-results.json",receipt)
    native=ROOT/"formal/.lake/build/bin/return_geometry"
    native_before=digest(native)
    calc=subprocess.run([str(Path.home()/".local/bin/calc"),"eval","--source",
                         str(ROOT/"checks/models/return-wave.maude"),
                         "--case","outside=wave(7,8)","--case","first=wave(7,7)",
                         "--case","mirror=wave(7,-7)","--brief"],
                        cwd=ROOT,text=True,capture_output=True,check=True)
    probes=json.loads(calc.stdout)
    for case,expected in zip(probes["cases"],("0","1/128","1/128"),strict=True):
        outcome=case["outcome"]
        if outcome["status"]!="value" or outcome["preview"]["term"]["text"]!=expected:
            raise AssertionError("Independent exact return wave failed")
    (OUT/"maude-probes.json").write_text(json.dumps(probes,indent=2)+"\n")
    env=dict(os.environ,OPENBLAS_NUM_THREADS="1",OMP_NUM_THREADS="1")
    subprocess.run([sys.executable,"-m","physics.run_geometry"],cwd=ROOT,check=True,env=env)
    after=manifest()
    if before!=after or native_before!=digest(native):
        report_path.unlink(missing_ok=True)
        raise RuntimeError("Sources/executor changed during the return geometry experiment")
    report=json.loads(report_path.read_text())
    if not report["passed"]: raise RuntimeError("Return geometry experiment failed")
    report["source_sha256"]=before
    report["source_manifest_after_execution"]=after
    report["native_executor_sha256"]=native_before
    report["formal_receipt_sha256"]=digest(receipt)
    report["maude_probes_sha256"]=digest(OUT/"maude-probes.json")
    report_path.write_text(json.dumps(report,indent=2,ensure_ascii=False)+"\n")
    print("PASS: return relations, measured growth, finite propagation, Green response and cut flux",flush=True)


if __name__=="__main__":
    main()
