"""Repeat the named executor and all preserved top-level comparison checks."""
from datetime import datetime,timezone
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'checks/evidence/incidence-returns'
STAGES=(
    ('incidence',('verify_incidence_returns.py',)),
    ('contact',('verify_contact_gravity.py',)),
    ('energy',('verify_energy_returns.py','--reuse-formal')),
    ('scale',('verify_scale_closure.py',)),
    ('physics',('verify_physics.py',)),
    ('bridges',('verify_bridges.py',)),
    ('returns',('verify_returns.py',)),
    ('geometry',('verify_geometry.py',)),
    ('coupled',('verify_coupled.py',)),
    ('continuum',('verify_continuum_gravity.py',)),
    ('radial',('verify_radial_returns.py','--reuse-formal')))


def main():
    OUT.mkdir(parents=True,exist_ok=True)
    result=dict(started=datetime.now(timezone.utc).isoformat(),stages=[],complete=False,passed=False)
    target=OUT/'regressions.json'
    for name,args in STAGES:
        command=[sys.executable,*args]
        log=OUT/(name+'-regression.log')
        print('Running',name,flush=True)
        with log.open('w') as stream:
            code=subprocess.run(command,cwd=ROOT,stdout=stream,stderr=subprocess.STDOUT).returncode
        result['stages'].append(dict(name=name,command=command,passed=code==0,exit_code=code,
            log=str(log.relative_to(ROOT)),sha256=sha256(log.read_bytes()).hexdigest()))
        target.write_text(json.dumps(result,indent=2)+'\n')
        if code:raise SystemExit(code)
    result.update(complete=True,passed=True,finished=datetime.now(timezone.utc).isoformat())
    target.write_text(json.dumps(result,indent=2)+'\n')
    print('PASS',len(STAGES),'comparison stages',flush=True)


if __name__=='__main__':main()
