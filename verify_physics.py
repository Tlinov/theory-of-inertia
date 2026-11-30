#!/usr/bin/env python3
"""Freeze physical source inputs before the scientific process imports them."""

from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
REPORT=ROOT/"checks"/"evidence"/"physics"/"results.json"


def manifest():
    paths=[]
    for pattern in ("*.py","*.json","requirements.txt"):
        paths.extend((ROOT/"physics").glob(pattern))
    return {str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest() for p in sorted(paths)}


def main():
    before=manifest()
    wrapper_before=sha256(Path(__file__).read_bytes()).hexdigest()
    # Remove the old success artifact: an interrupted/failed run cannot leave a
    # previous report looking like the outcome of this invocation.
    REPORT.unlink(missing_ok=True)
    subprocess.run([sys.executable,"-m","physics.run"],cwd=ROOT,check=True)
    after=manifest()
    result=json.loads(REPORT.read_text())
    wrapper_after=sha256(Path(__file__).read_bytes()).hexdigest()
    if before!=after or result["source_sha256"]!=before or wrapper_before!=wrapper_after:
        REPORT.unlink(missing_ok=True)
        raise RuntimeError("Physical sources changed before/during execution; report invalidated")
    if not result["passed"] or not all(result["checks"].values()):
        raise RuntimeError("Physical verification failed")
    result["external_verification"]={
        "source_manifest_before_imports":before,
        "wrapper_sha256":wrapper_after,
        "source_manifest_after_execution":after,
    }
    REPORT.write_text(json.dumps(result,indent=2)+"\n")
    print("PASS: physical equations, local evolution, independent core response, calibrated units",flush=True)


if __name__=="__main__":
    main()
