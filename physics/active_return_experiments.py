"""Small reproducible encounters using the active owned-return mechanism."""
from collections import Counter
from dataclasses import asdict
from itertools import product

from .active_returns import ActivePeriod, Contact, Exchange, Returned, open_period
from .active_return_forms import advance, learn_returns, reach_return
from .active_return_clocks import ActiveClockComparison
from .return_formation_experiment import formation_experiment


PORTS = ((1, 0), (0, 1))


def clock_world(three=False, phase=0):
    names = ('A', 'B', 'D') if three else ('A', 'B')
    reference = open_period('C', (0, 1, 0), PORTS)
    periods = {name: open_period(name, (0, 1, 1) if name=='B' else (0, 1, 0), PORTS)
               for name in names}
    for _ in range(phase):
        periods['A'].step()
    # Initial oriented relations are supplied; return widths and subsequent
    # meetings are determined by the participants that actually return.
    return ActivePeriod('ensemble', reference,
        {name: Contact(periods[name], (names[(i+1)%len(names)], name))
         for i, name in enumerate(names)}, names[0])


def clock_experiment(*, three=False, count=8, folded=False, phase=0):
    world = clock_world(three, phase)
    # Establish the observed repeatable boundaries in the same causal system.
    # The subsequent measuring interval begins at an actual C return.
    forms = learn_returns(world)
    observer = ActiveClockComparison('C', ('A','B','D') if three else ('A','B'), count)
    inventory, original = world.inventory(), world.physical()
    contacts, encounters, relocations = Counter(), [], Counter()
    last_places = {}
    driver_calls = 0
    trace = []
    for _ in range(10000):
        events = advance(world, forms if folded else None)
        driver_calls += 1
        observer.observe(events)
        trace.extend(events)
        for event in events:
            if isinstance(event, Exchange):
                contacts[event.contact] += 1
                if event.owner == world.identity:
                    encounters.append(asdict(event))
                    if event.arrived in last_places and last_places[event.arrived] != event.participation:
                        relocations[event.arrived] += 1
                    last_places[event.arrived] = event.participation
        world.validate()
        if world.inventory() != inventory:
            raise AssertionError('An actual constituent was lost or changed side')
        if observer.completed:
            break
    else:
        raise RuntimeError('Clock replies have not reached the reference')
    return dict(clocks=observer.report(), contacts=dict(contacts),
        encounters=encounters, relocations=dict(relocations), participants_conserved=True,
        driver_calls=driver_calls, executed_contacts=sum(contacts.values()),
        exact_events=[dict(kind=type(e).__name__, **asdict(e)) for e in trace],
        scope='Discrete relocation among actual participations; no geometric speed or attraction assigned'), world.physical(), original


def phase_experiment():
    result = []
    for phase in range(3):
        a, b = (open_period(n,(1,0,1),PORTS) for n in ('A','B'))
        for _ in range(phase): a.step()
        c = open_period('C',(0,1,0),PORTS)
        world = ActivePeriod('whole',c,{'left':Contact(a,('right','left')),
                                      'right':Contact(b,('left','right'))},'left')
        first = reach_return(world)
        boundary = world.physical()
        next_return = reach_return(world)
        result.append(dict(prepared_actual_contacts=phase,
            first_return_contacts=sum(isinstance(e,Exchange) for e in first),
            next_return_contacts=sum(isinstance(e,Exchange) for e in next_return),
            repeatable_boundary=boundary==world.physical(),
            child_returns=[e.owner for e in first if isinstance(e,Returned)]))
    return result


def run_experiments():
    periods = []
    for sides in product((0,1),repeat=3):
        period = open_period('P',sides,PORTS)
        original = period.physical()
        events = reach_return(period)
        periods.append(dict(sides=sides,contacts=sum(isinstance(e,Exchange) for e in events),
                            restored=period.physical()==original))
    formed, phases = formation_experiment(), phase_experiment()
    pairs = []
    for three in (False,True):
        raw, raw_state, _ = clock_experiment(three=three)
        folded, folded_state, _ = clock_experiment(three=three,folded=True)
        pairs.append(dict(three=three, detailed=raw, folded_calls=folded['driver_calls'],
            detailed_equals_folded=raw['exact_events']==folded['exact_events'] and raw_state==folded_state
                and raw['clocks']==folded['clocks']))
    checks = dict(side_changes_actual_return=len({r['contacts'] for r in periods})>1,
        local_claims_restore_intrinsic_state=all(r['restored'] for r in periods),
        active_nested_return=formed['pair_restored'] and formed['whole_restored'],
        self_formation=formed['passed'],
        actual_return_selects_route=all(r['repeatable_boundary'] for r in phases),
        detailed_equals_folded=formed['detailed_equals_folded'] and all(r['detailed_equals_folded'] for r in pairs),
        causal_clocks=all(r['detailed']['clocks']['completed'] for r in pairs),
        conserved_owners=formed['pair_inventory_conserved'] and formed['whole_inventory_conserved']
            and all(r['detailed']['participants_conserved'] for r in pairs),
        mutual_meetings=all(any(e['arrived']=='A' and e['displaced']=='B'
                               for e in r['detailed']['encounters']) for r in pairs),
        whole_relocation=all(r['detailed']['relocations'].get('A',0)>0 for r in pairs))
    return dict(passed=all(checks.values()), checks=checks, oriented_periods=periods,
        formation=formed, prepared_phases=phases, clock_experiments=pairs,
        scope=dict(own_returns_act_on_parent=True, side_selects_continuation=True,
            initially_supplied_oriented_relations=True, initial_ownership_supplied=True,
            composite_ownership_from_repeated_encounters=True,
            independent_signal_constituents=False, spontaneous_geometry=False,
            universal_closure_for_arbitrary_compositions=False, derived_attraction=False,
            derived_energy_mass=False))
