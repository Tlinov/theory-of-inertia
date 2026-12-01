#!/usr/bin/env python3
"""Build the proofs and reproduce named returns, clocks and inertial response."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

import verify
from physics.run_incidence import experiment,manifest,save_experiment
from physics.radial_experiment import radial_experiment
from physics.work_experiment import work_experiment
from checks.verify_incidence_ownership import local_balance_trials

ROOT=Path(__file__).resolve().parent
OUT=ROOT/'checks/evidence/incidence-returns'


def sources():
    return manifest() | verify.source_manifest() | {
        name:sha256((ROOT/name).read_bytes()).hexdigest() for name in
        ('verify_incidence_returns.py','checks/verify_incidence_ownership.py')}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--reuse-formal',action='store_true')
    args=parser.parse_args()
    OUT.mkdir(parents=True,exist_ok=True)
    before=sources()
    if not args.reuse_formal:
        subprocess.run([sys.executable,'verify.py'],cwd=ROOT,check=True)
    formal_bytes=(ROOT/'checks/evidence/formal-results.json').read_bytes()
    formal=json.loads(formal_bytes)
    if formal['status']!='passed' or formal['source_sha256']!=verify.source_manifest():
        raise RuntimeError('The proof/test receipt does not describe these sources')
    (OUT/'formal-results.json').write_bytes(formal_bytes)
    calc=shutil.which('calc') or str(Path.home()/'.local/bin/calc')
    result=subprocess.run([calc,'--workspace','checks','run','--source','models/incidence-cut.maude',
        'state(a,b,ready)','--transitions','9','--brief'],cwd=ROOT,text=True,capture_output=True,check=True)
    native=json.loads(result.stdout)
    if native['status']!='no_transition' or native['preview']['term']['text']!='state(a, b, closed)' or native['provenance']['transitions_committed']!=5:
        raise RuntimeError('Independent remote-return microsteps differ')
    print('Running live named-return experiments...',flush=True)
    data=experiment()
    summary=save_experiment(data,manifest())
    print('Running preserved radial and direct-work comparisons...',flush=True)
    controls=dict(radial=radial_experiment()['checks'],direct_work=work_experiment()['checks'])
    print('Checking ownership after every local action...',flush=True)
    local_balance=local_balance_trials()
    if before!=sources():raise RuntimeError('Sources changed during verification')
    names=re.findall(r'^theorem (\w+)',(ROOT/'formal/Distinguishability/IncidenceReturns.lean').read_text(),re.M)
    passed=data['mechanism_verified'] and all(all(c.values()) for c in controls.values())
    receipt=dict(passed=passed,requested_program_complete=False,source_sha256=before,
        source_sha256_after=sources(),experiment_sha256=sha256((OUT/'experiment.json').read_bytes()).hexdigest(),
        trace=summary['full_trace'],checks=data['checks'],comparisons=controls,native=native,
        proofs={'Distinguishability.'+n:formal['proofs']['theorems']['Distinguishability.'+n] for n in names},
        formal_receipt_sha256=sha256(formal_bytes).hexdigest(),
        science=data['scientific_status'],local_balance=local_balance)
    (OUT/'results.json').write_text(json.dumps(receipt,ensure_ascii=False,indent=2)+'\n')
    print('Mechanism checks:', 'PASS' if passed else 'FAIL',len(data['checks']),'; new theorems:',len(names))
    print('Energy calibration, universal attraction and phase capture remain open; see experiment.json.')
    if not passed:raise SystemExit(1)


if __name__=='__main__':main()
