#!/usr/bin/env python3
"""Audit proofs and reproduce the conditional counter-return energy extension."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys

from physics.run_energy_returns import manifest as runtime_manifest
import verify

ROOT=Path(__file__).resolve().parent
OUT=ROOT/'checks/evidence/energy-returns'


def manifest():
    paths=['verify_energy_returns.py','tests/test_energy_returns.py','checks/models/energy-rebinding.maude',
           'checks/models/four-contact-rectangle.maude','checks/measure_spatial_energy_bridge.py']
    return runtime_manifest() | verify.source_manifest() | {
        name:sha256((ROOT/name).read_bytes()).hexdigest() for name in paths}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--reuse-formal',action='store_true',help='Accept a passed formal receipt only when all its inputs still match')
    args=parser.parse_args();OUT.mkdir(parents=True,exist_ok=True)
    before=manifest()
    if not args.reuse_formal:subprocess.run([sys.executable,'verify.py'],cwd=ROOT,check=True)
    formal=json.loads((ROOT/'checks/evidence/formal-results.json').read_text())
    if formal['status']!='passed' or formal['source_sha256']!=verify.source_manifest():
        raise RuntimeError('Failed or stale formal/test receipt')
    calc=shutil.which('calc') or str(Path.home()/'.local/bin/calc')
    native=subprocess.run([calc,'--workspace','checks','run','--source','models/energy-rebinding.maude',
        '--case','recoil=world(units(0,2),units(2,2),units(4,2),links(0,4))',
        '--transitions','7','--observe','physical','--brief'],cwd=ROOT,text=True,capture_output=True,timeout=30)
    if native.returncode!=3:raise RuntimeError('Maude return failed: '+native.stdout+native.stderr)
    probe=json.loads(native.stdout)['cases'][0]
    if (probe['outcome']['provenance']['transitions_committed']!=7 or
        probe['observation']['outcome']['preview']['term']['text']!='picture(4, 1, 1, 4)' or
        probe['outcome']['preview']['last_state']['text']!=
        'closed(u(0) u(1) u(4) u(5), u(3), u(2), slot(link(0), u(0), u(3)) slot(link(1), u(1), u(3)) slot(link(2), u(4), u(3)) slot(link(3), u(5), u(3)))'):
        raise RuntimeError('Maude rebinding did not preserve the actual participants and links')
    bare=subprocess.run([calc,'--workspace','checks','run','--source','models/four-contact-rectangle.maude',
        '--case','relay=world(token(0,true),token(1,true),token(2,false),token(3,false),token(4,true),ready)',
        '--transitions','1','--observe','physical','--brief'],cwd=ROOT,text=True,capture_output=True,timeout=30)
    if bare.returncode!=3:raise RuntimeError('Bare relay control failed: '+bare.stdout+bare.stderr)
    counterexample=json.loads(bare.stdout)['cases'][0]
    if (counterexample['observation']['outcome']['preview']['term']['text']!='picture(3, 0)' or
        counterexample['outcome']['provenance']['transitions_committed']!=1 or
        counterexample['outcome']['preview']['last_state']['text']!=
        'world(token(0, true), token(1, true), token(4, true), token(3, false), token(2, false), done)'):
        raise RuntimeError('Bare contact did not reproduce its changed body inventory')
    subprocess.run([sys.executable,'-m','physics.run_energy_returns'],cwd=ROOT,check=True)
    subprocess.run([sys.executable,'checks/measure_spatial_energy_bridge.py'],cwd=ROOT,check=True)
    if before!=manifest():raise RuntimeError('Inputs changed during energy verification')
    report=json.loads((OUT/'results.json').read_text())
    report.update(verification_source_sha256=before,verification_source_sha256_after=manifest(),
        native_rebinding=probe,native_bare_contact_counterexample=counterexample,
        formal_receipt_sha256=sha256((ROOT/'checks/evidence/formal-results.json').read_bytes()).hexdigest())
    shutil.copyfile(ROOT/'checks/evidence/formal-results.json',OUT/'formal-results.json')
    (OUT/'results.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
    print('PASS: conservative counter-returns, recoil inertia, radiation and causal radar clocks')


if __name__=='__main__':main()
