#!/usr/bin/env python3
"""Freeze, prove and execute the four-contact moving-return experiment."""
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
OUT=ROOT/'checks/evidence/contact-gravity'


def digest(path):return sha256(path.read_bytes()).hexdigest()


def manifest():
    paths=list((ROOT/'physics').glob('*.py'))+list((ROOT/'physics').glob('*.json'))
    paths += [p for p in (ROOT/'formal').rglob('*.lean') if '.lake' not in p.parts]
    paths += [ROOT/p for p in ('verify.py','verify_continuum_gravity.py','physics/requirements.txt',
              'formal/lakefile.toml','formal/lake-manifest.json','formal/lean-toolchain','checks/models/contact-rank.maude')]
    return {str(p.relative_to(ROOT)):digest(p) for p in sorted(paths)}


def main():
    before=manifest();OUT.mkdir(parents=True,exist_ok=True)
    result=OUT/'results.json';result.unlink(missing_ok=True)
    subprocess.run([sys.executable,'verify.py'],cwd=ROOT,check=True)
    shutil.copyfile(ROOT/'checks/evidence/formal-results.json',OUT/'formal-results.json')
    calc=shutil.which('calc') or str(Path.home()/'.local/bin/calc')
    cases={'sum':('total(lift(three(7,-3,2)))','0'),
           'open':('channels(path(a,cons(a,cons(b,nil))))','three(1, 1, 0)'),
           'closed':('channels(path(a,cons(a,cons(b,cons(a,nil)))))','three(1, 0, -1)')}
    command=[calc,'--workspace',str(ROOT/'checks'),'eval','--source','models/contact-rank.maude','--brief']
    for name,(term,_) in cases.items():command+=['--case',f'{name}={term}']
    native=json.loads(subprocess.run(command,check=True,text=True,capture_output=True).stdout)
    if {c['id'] for c in native['cases']}!=set(cases):raise RuntimeError('Missing contact inventory case')
    for case in native['cases']:
        if case['exit_code'] or case['outcome']['preview']['term']['text']!=cases[case['id']][1]:
            raise RuntimeError('Native contact inventory differs')
    subprocess.run([sys.executable,'-m','physics.run_continuum_gravity'],cwd=ROOT,check=True,
                   env=dict(os.environ,OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1'))
    after=manifest()
    if before!=after:
        result.unlink(missing_ok=True)
        raise RuntimeError('Contact gravity sources changed during execution')
    report=json.loads(result.read_text())
    if not report['passed']:raise RuntimeError('Contact gravity check failed')
    report.update(source_sha256=before,source_manifest_after_execution=after,contact_maude=native,
                  formal_receipt_sha256=digest(OUT/'formal-results.json'))
    result.write_text(json.dumps(report,indent=2)+'\n')
    print('PASS: exact contact coordinates, A3 return channel, moving periods and clock/force laws',flush=True)


if __name__=='__main__':main()
