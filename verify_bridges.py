#!/usr/bin/env python3
"""Check formal exchange refinement and freeze all bridge inputs before imports."""

from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
OUT=ROOT/"checks/evidence/bridges"
REPORT=OUT/"results.json"


def digest(path): return sha256(path.read_bytes()).hexdigest()


def manifest():
    paths=list((ROOT/"physics").glob("*.py"))+list((ROOT/"physics").glob("*.json"))
    paths+=list((ROOT/"formal").rglob("*.lean"))
    paths=[p for p in paths if ".lake" not in p.parts]
    paths += [ROOT/"physics/requirements.txt",ROOT/"formal/lakefile.toml",
              ROOT/"formal/lake-manifest.json",ROOT/"formal/lean-toolchain",
              ROOT/"verify.py",ROOT/"verify_bridges.py",ROOT/"checks/models/phase-bridge.maude"]
    return {str(p.relative_to(ROOT)):digest(p) for p in sorted(paths)}


def main():
    before=manifest()
    OUT.mkdir(parents=True,exist_ok=True)
    REPORT.unlink(missing_ok=True)
    subprocess.run([sys.executable,str(ROOT/"verify.py")],cwd=ROOT,check=True)
    formal_receipt=OUT/"formal-results.json"
    shutil.copyfile(ROOT/"checks/evidence/formal-results.json",formal_receipt)
    binary=ROOT/"formal/.lake/build/bin/phase_bridge"
    binary_before=digest(binary)
    calc=subprocess.run([str(Path.home()/".local/bin/calc"),"eval","--source",
        str(ROOT/"checks/models/phase-bridge.maude"),
        "--case","binary=correlation(four(1,1,-1,-1))",
        "--case","coarse=correlation(mixNumerator(four(1,1,-1,-1)))",
        "--case","reverse=reverse(state(3,1))","--brief"],
        cwd=ROOT,capture_output=True,text=True,check=True)
    native=json.loads(calc.stdout)
    expected=["four(4, 0, -4, 0)","four(16, 0, -16, 0)","state(2, 3)"]
    for case,value in zip(native["cases"],expected,strict=True):
        if case["outcome"]["status"]!="value" or case["outcome"]["preview"]["term"]["text"]!=value:
            raise RuntimeError("Native discrete probe failed")
    (OUT/"maude-probes.json").write_text(json.dumps(native,indent=2)+"\n")
    subprocess.run([sys.executable,"-m","physics.run_bridges"],cwd=ROOT,check=True)
    after=manifest()
    if before!=after or binary_before!=digest(binary):
        REPORT.unlink(missing_ok=True)
        raise RuntimeError("Bridge source/executor changed during verification")
    result=json.loads(REPORT.read_text())
    if not result["passed"]: raise RuntimeError("Bridge verification failed")
    result["source_sha256"]=before
    result["source_manifest_after_execution"]=after
    result["native_phase_executor_sha256"]=binary_before
    result["formal_receipt_sha256"]=digest(formal_receipt)
    REPORT.write_text(json.dumps(result,indent=2)+"\n")
    print("PASS: binary refinement, discrete field limit, two-core force and clock experiments",flush=True)


if __name__=="__main__": main()
