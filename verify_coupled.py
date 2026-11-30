#!/usr/bin/env python3
"""Freeze all inputs before executing the unified local return experiment."""
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
OUT=ROOT/'checks/evidence/coupled'


def digest(path):return sha256(path.read_bytes()).hexdigest()


def manifest():
    paths=list((ROOT/'physics').glob('*.py'))+list((ROOT/'physics').glob('*.json'))
    paths += [p for p in (ROOT/'formal').rglob('*.lean') if '.lake' not in p.parts]
    paths += [ROOT/p for p in ('verify.py','verify_coupled.py','physics/requirements.txt','formal/lakefile.toml',
                               'formal/lake-manifest.json','formal/lean-toolchain')]
    return {str(p.relative_to(ROOT)):digest(p) for p in sorted(paths)}


def main():
    before=manifest();OUT.mkdir(parents=True,exist_ok=True)
    result_path=OUT/'results.json';result_path.unlink(missing_ok=True)
    subprocess.run([sys.executable,'verify.py'],cwd=ROOT,check=True)
    shutil.copyfile(ROOT/'checks/evidence/formal-results.json',OUT/'formal-results.json')
    subprocess.run([sys.executable,'-m','physics.run_coupled'],cwd=ROOT,check=True,
                   env=dict(os.environ,OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1'))
    after=manifest()
    if before!=after:
        result_path.unlink(missing_ok=True)
        raise RuntimeError('Coupled sources changed during execution')
    report=json.loads(result_path.read_text())
    if not report['passed']:raise RuntimeError('Coupled return check failed')
    report.update(source_sha256=before,source_manifest_after_execution=after,
                  formal_receipt_sha256=digest(OUT/'formal-results.json'))
    result_path.write_text(json.dumps(report,indent=2)+'\n')
    print('PASS: shared Hamiltonian, delayed response, 3D contact and outgoing energy',flush=True)


if __name__=='__main__':main()
