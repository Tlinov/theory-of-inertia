#!/usr/bin/env python3
"""Build the proved core, compare Maude root steps, and execute causal returns."""
import json
import re
from pathlib import Path
import shutil
import subprocess
import sys

import verify
from physics.run_scale_closure import OUT, manifest

ROOT = Path(__file__).resolve().parent


def probe(source, term, count, *, committed=None):
    calc = shutil.which('calc') or str(Path.home()/'.local/bin/calc')
    result = subprocess.run([calc, '--workspace', 'checks', 'run', '--source', source,
                             term, '--transitions', str(count), '--brief'], cwd=ROOT,
                            capture_output=True, text=True, timeout=30)
    committed = count if committed is None else committed
    if result.returncode != (3 if committed else 0):
        raise RuntimeError(result.stdout + result.stderr)
    receipt = json.loads(result.stdout)
    if receipt['provenance']['transitions_committed'] != committed:
        raise RuntimeError('The independent model did not execute the required actual contacts')
    return receipt


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    before = manifest()
    subprocess.run([sys.executable, 'verify.py'], cwd=ROOT, check=True)
    initial = 'world(node(0,token(0,1),1) node(1,token(1,0),0),fly(0,token(2,1),0),noneC)'
    closed = probe('models/scale-closure.maude', initial, 6)
    expected = 'world(node(0, token(0, 1), 1) node(1, token(1, 0), 0), fly(0, token(2, 1), 0), noneC)'
    if closed['preview']['last_state']['text'] != expected:
        raise RuntimeError('The independent full return did not restore all tagged participants')
    joined = probe('models/scale-closure.maude',
        'world(node(0,token(2,1),0) node(1,token(3,0),1),held(0,token(0,1),0) held(1,token(1,0),1),claim(0,1))',1)
    expected_join = 'world(node(0, token(2, 1), 1) node(1, token(3, 0), 0), fly(0, token(0, 1), 1) fly(1, token(1, 0), 0), noneC)'
    if joined['preview']['last_state']['text'] != expected_join:
        raise RuntimeError('Independent successor exchange differs from the executable rule')
    retained = probe('models/scale-closure.maude',
        'world(node(0,token(0,1),0) node(1,token(1,0),1),fly(0,token(2,1),0),claim(0,1))',1)
    if retained['preview']['last_state']['text'] != (
            'world(node(0, token(2, 1), 0) node(1, token(1, 0), 1), held(0, token(0, 1), 0), claim(0, 1))'):
        raise RuntimeError('An unfinished return must retain the actual displaced participant')
    bad_input = 'world(token(3,0),cell(0,token(0,1)) cell(1,token(1,2)) cell(2,token(2,0)))'
    trapped4 = probe('models/continuation-ownership.maude', bad_input, 4)
    trapped6 = probe('models/continuation-ownership.maude', bad_input, 6)
    if trapped4['preview']['last_state']['text'] != trapped6['preview']['last_state']['text']:
        raise RuntimeError('The rejected ownership law did not reproduce its trapped continuation')
    oriented_input = 'world(token(0,1),0,node(0,token(1,0),1,0) node(1,token(2,1),0,1))'
    oriented = probe('models/oriented-return.maude', oriented_input, 4)
    oriented_expected = 'world(token(0, 1), 0, node(0, token(1, 0), 1, 0) node(1, token(2, 1), 0, 1))'
    if oriented['preview']['last_state']['text'] != oriented_expected:
        raise RuntimeError('Oriented contact return differs from the executed four contacts')
    erased_input = 'world(token(0,0),0,node(0,token(1,0),1,0) node(1,token(2,0),0,1))'
    erased4 = probe('models/oriented-return.maude', erased_input, 4)
    erased6 = probe('models/oriented-return.maude', erased_input, 6)
    if (erased4['preview']['last_state']['text'] == erased6['preview']['last_state']['text'] or
        erased6['preview']['last_state']['text'] != oriented_expected.replace('token(0, 1)','token(0, 0)').replace('token(2, 1)','token(2, 0)')):
        raise RuntimeError('Erasing orientation failed to change the executed return')
    exits = [probe('models/oriented-return.maude', f'wait(held(7,41,83),received(7,{side}))', 1)
             for side in (0,1)]
    if [e['preview']['last_state']['text'] for e in exits] != ['leave(41)','leave(83)']:
        raise RuntimeError('The actual returned side did not select its owned continuation')
    foreign = probe('models/oriented-return.maude', 'wait(held(7,41,83),received(9,1))', 1, committed=0)
    if foreign['status'] != 'no_transition':
        raise RuntimeError('A foreign return incorrectly resumed the waiting continuation')
    formation = {}
    for label,term,expected in (
        ('first','fresh(pair(7,9,11),clear)','continuing(pair(7, 9, 11))'),
        ('same','retained(pair(7,9,11),pair(7,9,11),clear)','formed(pair(7, 9, 11))'),
        ('different_owner','retained(pair(7,9,11),pair(7,8,11),clear)','continuing(pair(7, 8, 11))')):
        result=probe('models/return-formation.maude',term,1)
        if result['preview']['last_state']['text']!=expected:
            raise RuntimeError('Independent retained-return confirmation differs: '+label)
        formation[label]=result
    formation['unreturned']=probe('models/return-formation.maude',
        'retained(pair(7,9,11),pair(7,9,11),open)',1,committed=0)
    if formation['unreturned']['status']!='no_transition':
        raise RuntimeError('An open debt was hidden inside a new whole')
    subprocess.run([sys.executable, '-m', 'physics.run_scale_closure'], cwd=ROOT, check=True)
    if before != manifest():
        raise RuntimeError('Inputs changed during the experiment')
    report = json.loads((OUT/'results.json').read_text())
    report['native'] = dict(full_return=closed, retained_departure=retained, mutual=joined, rejected_law_after_four=trapped4,
                            rejected_law_after_six=trapped6, oriented_return=oriented,
                            erased_side_four=erased4, erased_side_six=erased6,
                            returned_side_exits=exits, foreign_return_rejected=foreign)
    report['native']['return_formation'] = formation
    formal = json.loads((ROOT/'checks/evidence/formal-results.json').read_text())
    if formal['status'] != 'passed' or formal['source_sha256'] != verify.source_manifest():
        raise RuntimeError('The formal receipt no longer covers the executed sources')
    report['formal'] = dict(theorems={n:a for n,a in formal['proofs']['theorems'].items()
                           if n.rsplit('.',1)[-1] in re.findall(r'^theorem\s+(\w+)',
                               (ROOT/'formal/Distinguishability/ScaleClosure.lean').read_text(),re.M)},
                           toolchain=formal['proofs']['toolchain'])
    active_names = re.findall(r'^theorem\s+(\w+)',
                              (ROOT/'formal/Distinguishability/ActiveReturns.lean').read_text(), re.M)
    report['formal']['active_theorems'] = {n:a for n,a in formal['proofs']['theorems'].items()
                                          if n.rsplit('.',1)[-1] in active_names}
    formation_names = re.findall(r'^theorem\s+(\w+)',
        (ROOT/'formal/Distinguishability/ReturnFormation.lean').read_text(),re.M)
    report['formal']['formation_theorems'] = {n:a for n,a in formal['proofs']['theorems'].items()
                                            if n.rsplit('.',1)[-1] in formation_names}
    (OUT/'results.json').write_text(json.dumps(report, ensure_ascii=False, indent=2)+'\n')
    print('PASS: exact scale closure, native contact controls and causal comparison in one system')


if __name__ == '__main__': main()
