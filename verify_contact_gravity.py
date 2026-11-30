#!/usr/bin/env python3
"""Prove local invariants and reproduce the causal periodic executor."""
from hashlib import sha256
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
OUT=ROOT/'checks/evidence/periodic-executor'


def manifest():
    from physics.run_contact_gravity import manifest as executor_manifest
    paths=[ROOT/'verify_contact_gravity.py',ROOT/'physics/seam_returns.py',
           ROOT/'tests/test_periodic_executor.py',ROOT/'checks/models/return-seam.maude',
           ROOT/'checks/models/paired-return.maude',ROOT/'checks/models/two-half-work.maude']
    paths += [p for p in (ROOT/'formal').rglob('*.lean') if '.lake' not in p.parts]
    return executor_manifest() | {str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest() for p in paths}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--reuse-execution',action='store_true',help='Use a completed executor receipt only if its source hashes still match')
    args=parser.parse_args()
    OUT.mkdir(parents=True,exist_ok=True)
    before=manifest()
    subprocess.run([sys.executable,'verify.py'],cwd=ROOT,check=True)
    subprocess.run([sys.executable,'-m','unittest','discover','-s','tests','-p','test_periodic_executor.py'],cwd=ROOT,check=True)
    calc=shutil.which('calc') or str(Path.home()/'.local/bin/calc')
    result=subprocess.run([calc,'--workspace','checks','run','--source','models/return-seam.maude',
        '--case','seam=world(token(0,a),token(1,b),token(2,b),token(3,a),1,0,2,ready)',
        '--transitions','9','--observe','physical','--brief'],cwd=ROOT,text=True,capture_output=True)
    if result.returncode != 3:
        raise RuntimeError('Native seam must reach the exact nine-contact boundary')
    native=json.loads(result.stdout)
    case=native['cases'][0]
    expected='picture(token(2, b), token(1, b), token(0, a), token(3, a), 0, 2, 1)'
    if (case['outcome']['provenance']['transitions_committed'] != 9 or
        case['observation']['outcome']['preview']['term']['text'] != expected):
        raise RuntimeError('Native seam failed to preserve tagged body and helper')
    pair_result=subprocess.run([calc,'--workspace','checks','run','--source','models/paired-return.maude',
        '--case','pair=world(unit(0) unit(1),unit(2) unit(3),nil,nil,nil,nil,ready)',
        '--transitions','6','--observe','physical','--brief'],cwd=ROOT,text=True,capture_output=True)
    if pair_result.returncode != 3:
        raise RuntimeError('Native pair must complete its six owned transfers')
    pair_native=json.loads(pair_result.stdout)
    pair_case=pair_native['cases'][0]
    if (pair_case['outcome']['provenance']['transitions_committed'] != 6 or
        pair_case['observation']['outcome']['preview']['term']['text'] !=
        'ownership(unit(2) unit(3) unit(0) unit(1), nil, nil, nil, nil, nil, closed)'):
        raise RuntimeError('Native pair created or lost a participant')
    work_result=subprocess.run([calc,'--workspace','checks','run','--source','models/two-half-work.maude',
        '--case','work=state(token(0) token(1) token(2) token(3),nil,a b c d e f g h,nil,begin,0,0)',
        '--transitions','33','--observe','physical','--brief'],cwd=ROOT,text=True,capture_output=True)
    if work_result.returncode!=3:
        raise RuntimeError('Native two-half return must complete its 33 named transitions')
    work_native=json.loads(work_result.stdout)
    work_case=work_native['cases'][0]
    if (work_case['outcome']['provenance']['transitions_committed']!=33 or
        work_case['observation']['outcome']['preview']['term']['text']!=
        'picture(nil, token(0) token(1) token(2) token(3), a b c d e f g h, 16, 4)'):
        raise RuntimeError('Native two-half work failed the actual 16-passage count')
    if args.reuse_execution:
        from physics.run_contact_gravity import manifest as executor_manifest
        receipt=json.loads((OUT/'results.json').read_text())
        if (not receipt['passed'] or receipt['source_sha256']!=executor_manifest()
            or receipt['source_sha256_after']!=executor_manifest()):
            raise RuntimeError('Execution receipt is failed or belongs to different sources')
    else:
        subprocess.run([sys.executable,'-m','physics.run_contact_gravity'],cwd=ROOT,check=True)
    if before!=manifest():
        raise RuntimeError('Sources changed during verification')
    report=json.loads((OUT/'results.json').read_text())
    report.update(verification_source_sha256=before,verification_source_sha256_after=manifest(),
                  native_seam=native,native_pair_return=pair_native,native_two_half_work=work_native,
                  formal_receipt_sha256=sha256((ROOT/'checks/evidence/formal-results.json').read_bytes()).hexdigest())
    shutil.copyfile(ROOT/'checks/evidence/formal-results.json',OUT/'formal-results.json')
    (OUT/'results.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
    print('PASS: causal periodic execution, tagged returns, transport, clock exchange and phase encounters')


if __name__=='__main__':
    main()
