"""Reproduce the same three-body period law with and without whole-world folds.

Controls: literal native ports, native ports with shared body forms, and
the compiled joint continuation using that same native port implementation.
"""
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
import random

from checks.verify_compiled_returns import ROOT, normalize, world_for, subprocess_measure

OUT = ROOT/'checks/evidence/compiled-returns'


def inputs():
    path = OUT/'cyclic-inputs.json'
    if path.exists():
        return json.loads(path.read_text())
    base = json.loads((OUT/'inputs.json').read_text())
    seed = random.SystemRandom().getrandbits(48)
    rng = random.Random(seed)
    cases = [dict(c, id='cyclic-'+c['id'], order='cyclic', native=True) for c in base['coupled']]
    large = dict(cases[0], id='cyclic-moving-large', window=4, prepare=4, budget=1_000_000,
                 cores={n: rng.randrange(12, 25) for n in ('A', 'B', 'C')},
                 phases={n: rng.randrange(8) for n in ('A', 'B', 'C')})
    dense = dict(cases[1], id='cyclic-mutual-field', field=True, field_carriers=48,
                 prepare=32, window=8, budget=1_000_000,
                 cores={'A': 1, 'B': 2, 'C': 1})
    cases.extend((large, dense))
    result = dict(seed=seed, generated=datetime.now(timezone.utc).isoformat(),
                  scope='owned return bodies; no inverse-square force inserted', cases=cases)
    path.write_text(json.dumps(result, indent=2)+'\n')
    return result


def replay(case):
    # Use the readable scheduler for a complete state comparison after each
    # composite action. Native application is checked by dedicated unit tests
    # and the independent native controls below.
    case = dict(case, native=False)
    a, b = world_for(case, False), world_for(case, True)
    actions = checkpoints = 0
    budget = case.get('budget', 300_000)
    while not a.reader.complete and actions < budget:
        skipped = b.fold_quiet_rounds(budget-actions)
        if skipped:
            for _ in range(skipped):
                a.advance()
            actions += skipped
            assert normalize(a.bodies) == normalize(b.bodies)
            assert a.network.residents == b.network.residents
            assert normalize(a.network.channels) == normalize(b.network.channels)
            assert a.network.ready == b.network.ready
            assert a.network.observed_returns == b.network.observed_returns
            assert a.contacts == b.contacts
            checkpoints += 1
        else:
            assert a.advance() == b.advance()
            actions += 1
        assert a.reader.complete == b.reader.complete
    assert a.reader.complete, (case['id'], 'comparison horizon not reached')
    left, right = a.report(), b.report()
    left.pop('evaluated_body_contacts'); right.pop('evaluated_body_contacts')
    assert normalize(left) == normalize(right), case['id']
    assert normalize(a.network.channels) == normalize(b.network.channels)
    assert a.network.residents == b.network.residents
    return dict(id=case['id'], local_actions=actions, complete_fold_states_checked=checkpoints,
                skipped_local_actions=b.folded_world_actions, full_causal_outputs_equal=True,
                movements=len(left['movements']), radiation_emitted=left['radiation_emitted'],
                field_crossings=sum(entry[3] for entry in left['field_crossings']),
                return_debt_events=len(left['return_debt_events']))


def main():
    cases = inputs()
    sources = [*sorted((ROOT/'physics').glob('*.py')), ROOT/'physics/native_ports.c',
               Path(__file__), ROOT/'checks/verify_compiled_returns.py',
               ROOT/'formal/Distinguishability/CompiledReturns.lean']
    manifest = lambda: {str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest() for p in sources}
    before = manifest()
    result = dict(scope=cases['scope'], complete=False, source_sha256=before,
                  inputs_sha256=sha256((OUT/'cyclic-inputs.json').read_bytes()).hexdigest(),
                  cases=[], native_extension_build='cached installation; trajectory preparation included')
    for case in cases['cases']:
        print('Replaying whole-world folds:', case['id'], flush=True)
        row = dict(id=case['id'], replay=replay(case), measurements=[])
        variants = [('native_literal', False, False), ('native_shared', True, False),
                    ('periodic_world', True, True)]
        for label, folded, world_folding in variants:
            selected = dict(case, world_folding=world_folding)
            print('Measuring', label, flush=True)
            sample = subprocess_measure(selected, folded)
            sample['executor'] = label
            row['measurements'].append(sample)
        assert len({v['final_state_sha256'] for v in row['measurements']}) == 1
        best = min(row['measurements'][:2], key=lambda v: v['total_seconds'])
        fast = row['measurements'][2]
        row['speedup_vs_best_native'] = best['total_seconds']/fast['total_seconds']
        row['fresh_process_speedup_vs_best_native'] = min(v['fresh_process_seconds'] for v in row['measurements'][:2])/fast['fresh_process_seconds']
        row['fewer_interpreted_local_actions_factor'] = fast['local_actions']/fast['evaluated_local_actions']
        result['cases'].append(row)
        (OUT/'cyclic-results.json').write_text(json.dumps(result, indent=2)+'\n')
    assert before == manifest(), 'Sources changed during verification'
    result['complete'] = True
    result['finished'] = datetime.now(timezone.utc).isoformat()
    (OUT/'cyclic-results.json').write_text(json.dumps(result, indent=2)+'\n')
    print('PASS: full coupled states and native controls', flush=True)


if __name__ == '__main__':
    main()
