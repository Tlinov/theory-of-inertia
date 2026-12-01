#!/usr/bin/env python3
"""Check fraction-bar admission, owned retention, and its live 3D contact."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

import verify
from physics.run_contact_gravity import manifest
from physics.radial_experiment import radial_experiment

ROOT=Path(__file__).resolve().parent
OUT=ROOT/'checks/evidence/radial-returns'


def sources():
    names=('verify_radial_returns.py','tests/test_radial_returns.py','checks/models/radial-returns.maude',
        'checks/models/circle-place.maude','checks/models/fraction-figure.maude')
    return manifest() | verify.source_manifest() | {n:sha256((ROOT/n).read_bytes()).hexdigest() for n in names}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--reuse-formal',action='store_true')
    args=parser.parse_args()
    OUT.mkdir(parents=True,exist_ok=True)
    before=sources()
    if not args.reuse_formal:
        subprocess.run([sys.executable,'verify.py'],cwd=ROOT,check=True)
    formal=json.loads((ROOT/'checks/evidence/formal-results.json').read_text())
    if formal['status']!='passed' or formal['source_sha256']!=verify.source_manifest():
        raise RuntimeError('Formal/test receipt is failed or stale')
    calc=shutil.which('calc') or str(Path.home()/'.local/bin/calc')
    native=subprocess.run([calc,'--workspace','checks','run','--source','models/radial-returns.maude',
        '--case','held=state(nil,AA ; BB ; nil,none,u(0),ready,none)',
        '--case','released=state(nil,AA ; BB ; nil,none,u(0) u(1),ready,none)',
        '--transitions','32','--brief'],cwd=ROOT,text=True,capture_output=True,check=True)
    probes=json.loads(native.stdout)
    expected=('state(nil, BB ; BB ; nil, u(0), none, ready, none)',
              'state(nil, AA ; AA ; nil, none, none, ready, u(0) u(1))')
    for case,term,steps in zip(probes['cases'],expected,(3,8),strict=True):
        out=case['outcome']
        if (out['status']!='no_transition' or out['preview']['term']['text']!=term or
                out['provenance']['transitions_committed']!=steps):
            raise RuntimeError('Native radial return differs from the owned microsteps')
    references={}
    for name,inputs,expected in (
        ('circle-place',('strike(AA ; BB ; nil)','strike(BB ; BB ; nil)','untilEmit(AA ; AA ; BB ; nil)'),
         ('< BB ; BB ; nil | false >','< AA ; AA ; nil | true >','4')),
        ('fraction-figure',('turnOver(A / B)','turnOver(B / B)','turnOver(B / A)','turnOver(A / A)'),
         ('B / B','B / A','A / A','A / B'))):
        command=[calc,'--workspace','checks','eval','--source',f'models/{name}.maude']
        for i,term in enumerate(inputs):command.extend(('--case',f'probe{i}={term}'))
        output=subprocess.run([*command,'--brief'],cwd=ROOT,text=True,capture_output=True,check=True)
        reference=json.loads(output.stdout)
        actual=tuple(c['outcome']['preview']['term']['text'] for c in reference['cases'])
        if actual!=expected:raise RuntimeError('Referenced circle model differs: '+name)
        references[name]=reference
    experiment=radial_experiment()
    if before!=sources():raise RuntimeError('Inputs changed during radial verification')
    report=dict(passed=experiment['passed'],checks=experiment['checks'],
        source_sha256=before,source_sha256_after=sources(),native=probes,references=references,experiment=experiment,
        formal={n:a for n,a in formal['proofs']['theorems'].items() if n in {
            'Distinguishability.'+name for name in re.findall(r'^theorem (\w+)',
                (ROOT/'formal/Distinguishability/RadialReturns.lean').read_text(),re.M)}})
    (OUT/'results.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
    print('PASS' if report['passed'] else 'FAIL',report['checks'])
    for case in experiment['impacts']:
        a=case['result']['retention']['A']
        print('arrivals',case['arrivals'],'W',a['energy_units'],'J',a['momentum'],
              'L',a['retained_incidence'],'held',a['radial_participants'])
    if not report['passed']:raise SystemExit(1)


if __name__=='__main__':main()
