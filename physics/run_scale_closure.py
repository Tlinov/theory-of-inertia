"""Reproduce composed returns and signal-defined clock comparisons."""
from collections import Counter
from copy import deepcopy
from dataclasses import asdict
from hashlib import sha256
import json
from pathlib import Path
import random

from .continuation_core import MutualReturn, seed_periods
from .continuation_clocks import CausalComparison
from .return_forms import ReturnForm, ReturnObserver, advance_to_boundary
from .active_return_experiments import run_experiments as active_experiments

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT/'checks/evidence/scale-closure'


def manifest():
    paths = ['physics/continuation_core.py', 'physics/return_forms.py',
             'physics/continuation_clocks.py', 'physics/run_scale_closure.py',
             'tests/test_scale_closure.py', 'verify_scale_closure.py',
             'checks/models/scale-closure.maude', 'checks/models/continuation-ownership.maude']
    paths += ['physics/active_returns.py','physics/active_return_forms.py','physics/active_return_clocks.py',
              'physics/active_return_experiments.py','tests/test_active_returns.py','checks/models/oriented-return.maude']
    paths += ['physics/return_formation.py','physics/return_formation_experiment.py',
              'tests/test_return_formation.py','checks/models/return-formation.maude']
    paths += [str(p.relative_to(ROOT)) for p in (ROOT/'formal/Distinguishability').glob('*.lean')]
    paths += ['formal/Distinguishability.lean', 'formal/lean-toolchain', 'formal/lakefile.toml']
    return {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sorted(paths)}


def clock_world(three=False):
    sizes = {'A': 2, 'B': 2, 'C': 3}
    links = [('A', 0, 'B', 0), ('A', 1, 'C', 0), ('B', 1, 'C', 1)]
    if three:
        sizes = {'A': 2, 'B': 2, 'D': 2, 'C': 3}
        links = [('A', 0, 'B', 0), ('A', 1, 'D', 0), ('B', 1, 'C', 0), ('D', 1, 'C', 1)]
    return seed_periods({name: [i % 2 for i in range(size)] for name, size in sizes.items()},
        mutual=tuple(MutualReturn(str(i), f'{a}/{p}', f'{b}/{q}', True)
                     for i, (a, p, b, q) in enumerate(links)))


def clock_experiment(*, three=False, count=8, audit_independent=False, order='fifo'):
    world = clock_world(three)
    comparison = CausalComparison(world, 'C', tuple(n for n in world.passages if n != 'C'), count)
    contacts, organizations = Counter(), Counter()
    events, independent = [], 0
    random_order = random.Random(11)
    if order not in ('fifo','reverse','random'):
        raise ValueError('Unknown order of enabled events')
    for _ in range(100000):
        enabled = world.enabled()
        if not enabled:
            raise AssertionError('The specified relational experiment deadlocked')
        if audit_independent:
            for i, a in enumerate(enabled):
                for b in enabled[i+1:]:
                    if not world.footprint(a).isdisjoint(world.footprint(b)):
                        continue
                    wa, wb, ca, cb = deepcopy(world), deepcopy(world), deepcopy(comparison), deepcopy(comparison)
                    for action in (a, b): ca.observe(wa, wa.step(action))
                    for action in (b, a): cb.observe(wb, wb.step(action))
                    if wa.snapshot() != wb.snapshot() or ca.report() != cb.report():
                        raise AssertionError('Independent events changed the physical result or delivered readout')
                    if [(o.returns, o.contacts) for o in ca.observers.values()] != [
                            (o.returns, o.contacts) for o in cb.observers.values()]:
                        raise AssertionError('A diagnostic return depended on an independent interleaving')
                    independent += 1
        action = enabled[0] if order=='fifo' else enabled[-1] if order=='reverse' else random_order.choice(enabled)
        event = world.step(action)
        world.validate()
        comparison.observe(world, event)
        contacts.update(event.contacts)
        organizations[tuple(sorted(map(len, world.components())))] += 1
        events.append(dict(action=action, event=asdict(event)))
        if world.inventory() != world.initial_inventory:
            raise AssertionError('A participant was created, lost or changed orientation')
        if comparison.completed:
            break
    else:
        raise AssertionError('The causal comparison did not receive every actual reply')
    return dict(clocks=comparison.report(), participants_conserved=True, contacts=dict(contacts),
                execution_order=order,
                events=events, independent_pairs_checked=independent,
                component_organizations=[dict(sizes=k, observations=v) for k, v in sorted(organizations.items())],
                scope='Mutable owned relations, recurring mutual encounters, full tagged return readings; no mass or attraction assignment')


def closure_experiment():
    rows = []
    for size in range(1, 9):
        world = seed_periods({'A': [i % 2 for i in range(size)]})
        observer = ReturnObserver(world, 'A')
        original = world.snapshot()
        while not observer.returns:
            observer.observe(world, world.step(('arrive', 'A')))
        rows.append(dict(participations=size, literal_contacts=observer.contacts,
                         tagged_state_restored=world.snapshot()==original))
    world = seed_periods({'A': [1, 0, 1]})
    folded = ReturnForm.discover(world, 'A/0').full_returns(world, 'A', 10**9)
    return dict(periods=rows, folded_own_returns=folded['own_returns'],
                represented_contacts=folded['contacts'], applied_contact_updates=0,
                scope='Exact private returns; no boundary encounter may occur inside the omitted interval')


def interruption_experiment():
    encounter = MutualReturn('AB', 'A/2', 'B/1')
    raw = seed_periods({'A': [1, 0, 1, 0], 'B': [0, 1]}, mutual=(encounter,))
    folded = deepcopy(raw)
    first = advance_to_boundary(raw, 'A', folded=False)
    second = advance_to_boundary(folded, 'A', folded=True)
    before = ReturnForm.discover(folded, 'A/0')
    same = first == second and raw.snapshot() == folded.snapshot()
    events = list(first)
    for action in (('arrive', 'B'), ('arrive', 'A'), ('arrive', 'B'), ('mutual', 'AB')):
        a, b = raw.step(action), folded.step(action)
        same = same and a == b and raw.snapshot() == folded.snapshot()
        events.append(a)
    return dict(detailed_equals_folded=same, prefix_contacts=len(first),
                old_form_invalidated=not before.valid(folded),
                actual_common_period=raw.components(), events=[asdict(e) for e in events])


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    before = manifest()
    active = active_experiments()
    pair = clock_experiment(audit_independent=True)
    triple = clock_experiment(three=True, audit_independent=True)
    closure, interrupted = closure_experiment(), interruption_experiment()
    orders = []
    for three in (False,True):
        for order in ('fifo','reverse','random'):
            result = clock_experiment(three=three, count=2, order=order)
            orders.append(dict(three=three,order=order,completed=result['clocks']['completed'],
                full_returns={r['period']:r['own_returns'] for r in result['clocks']['readings']},
                contacts={r['period']:r['contacts'] for r in result['clocks']['readings']}))
    checks = dict(full_returns=all(r['tagged_state_restored'] for r in closure['periods']),
                  active_owned_returns=active['passed'],
                  observed_return_lengths=all(r['literal_contacts']==r['participations']*(r['participations']+1)
                                             for r in closure['periods']),
                  exposed_interruption=interrupted['detailed_equals_folded'] and interrupted['old_form_invalidated'],
                  pair_clock_receipts=pair['clocks']['completed'], triple_clock_receipts=triple['clocks']['completed'],
                  ordinary_reference=pair['clocks']['transmissions'][1]['own_return']-
                                     pair['clocks']['transmissions'][0]['own_return']==8,
                  participants=pair['participants_conserved'] and triple['participants_conserved'],
                  four_contacts=set(pair['contacts'])=={'00','01','10','11'},
                  independent_readouts=pair['independent_pairs_checked']>0 and triple['independent_pairs_checked']>0,
                  full_returns_across_orders=all(set(r['full_returns'].values())=={2} for r in orders),
                  inputs_unchanged=before==manifest())
    report = dict(passed=all(checks.values()), checks=checks, source_sha256=before, source_sha256_after=manifest(),
                  closure=closure, interruption=interrupted, pair=pair, three_interacting_periods=triple,
                  execution_orders=orders,
                  active_returns=active,
                  scope=dict(same_recursive_handover=True, full_future_arrivals_proved=True,
                    spontaneous_choice_of_initial_relations=False, emergent_three_dimensional_geometry=False,
                    universal_observer_change_law=False, gravity_or_mass_energy_derived=False,
                    independent_subject_review=False))
    report['scope']['composite_ownership_from_repeated_encounters'] = True
    (OUT/'results.json').write_text(json.dumps(report, ensure_ascii=False, indent=2)+'\n')
    if not report['passed']:
        raise AssertionError(checks)
    print('PASS: composed returns, exposed encounters, conserved participants and delivered clock replies')
    print('Active wholes:', active['formation']['pair_contacts'], active['formation']['whole_contacts'],
          'contacts; detailed/folded state and ordered events agree')
    print('Discovered memberships:', [(r['members'],r['after_contacts'])
                                    for r in active['formation']['detailed']['formations']])
    for case in active['clock_experiments']:
        print('Active clocks:', [(r['period'],r['own_returns'],r['contacts'])
              for r in case['detailed']['clocks']['readings']])
    print('Pair:', [(r['period'],r['own_returns'],r['contacts']) for r in pair['clocks']['readings']])
    print('Three:', [(r['period'],r['own_returns'],r['contacts']) for r in triple['clocks']['readings']])


if __name__ == '__main__': main()
