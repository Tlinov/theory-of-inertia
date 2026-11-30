"""Unmarked shared participations: discovered AB, then discovered ABC."""
from copy import deepcopy
from dataclasses import asdict

from .active_returns import ActivePeriod, Exchange, Returned, open_period
from .active_return_forms import descendants
from .return_formation import ReturnFabric, Participation, Formed, MutualClosed


def shared_world(*, names=('A','B','C'), swap_neighbors=False, phase=0, reverse_storage=False):
    ports = ((1,0),(0,1))
    a = open_period(names[0],(1,0,1),ports)
    b = open_period(names[1],(0,1,0),ports)
    c = open_period(names[2],(1,0,1),ports)
    for _ in range(phase): b.step()
    residents = (c,b) if swap_neighbors else (b,c)
    rows = [('q',Participation(residents[0],'r')),('r',Participation(residents[1],'q'))]
    if reverse_storage: rows.reverse()
    return ReturnFabric(a,dict(rows),'q')


def execute(world, *, folded=False, exposed=(), limit=10000):
    inventory = world.inventory()
    initial_roots = tuple(p.identity for p in world.roots())
    initial_parts = tuple(type(p).__name__ for p in world.roots())
    initial_composites = sum(any(isinstance(member,ActivePeriod) for member in period.members())
        for root in world.roots() for period in descendants(root))
    traces, formations, closures = [], [], []
    calls = contact_count = 0
    while world.reached is not None:
        events = world.step(folded=folded,exposed=exposed)
        calls += 1
        traces.extend(events)
        for event in events:
            contact_count += isinstance(event,Exchange)
            if isinstance(event,MutualClosed):
                closures.append(dict(**asdict(event),after_contacts=contact_count))
            if isinstance(event,Formed):
                form = world.retained[event.owner]
                formations.append(dict(**asdict(event),after_contacts=contact_count,
                    observed_return_contacts=sum(isinstance(e,Exchange) for e in form.events),
                    active_members=tuple(p.identity for p in descendants(world.carrier)),
                    own_debts=tuple(world.unreturned), waiting_departure=world.departure))
        world.validate()
        if world.inventory()!=inventory:
            raise AssertionError('Contraction lost or duplicated an actual constituent')
        if calls>=limit:
            raise RuntimeError('The retained mutual return has not completed within the observation horizon')
    completed_formation_contacts = contact_count
    completed_formation_calls = calls
    boundary = world.physical()
    own_trace = []
    while True:
        events = world.step(folded=folded,exposed=exposed)
        traces.extend(events); own_trace.extend(events); calls += 1
        if any(isinstance(e,Returned) and e.owner==world.carrier.identity for e in events):
            break
        if calls>=limit:
            raise RuntimeError('The newly formed whole has not returned')
    return dict(initial_roots=initial_roots, initial_root_types=initial_parts,
        initial_composites=initial_composites,
        formations=formations, mutual_closures=closures,
        formation_contacts=completed_formation_contacts, formation_calls=completed_formation_calls,
        total_calls=calls, whole_return_calls=calls-completed_formation_calls,
        whole_return_contacts=sum(isinstance(e,Exchange) for e in own_trace),
        whole_restored=world.physical()==boundary, participants_conserved=world.inventory()==inventory,
        first_return_owners=[e.owner for e in own_trace if isinstance(e,Returned)],
        exact_events=[dict(kind=type(e).__name__,**asdict(e)) for e in traces]), world.physical()


def formation_experiment():
    original = shared_world()
    raw,state = execute(deepcopy(original))
    fast,folded_state = execute(deepcopy(original),folded=True)
    shifted,_ = execute(shared_world(phase=1))
    reordered,_ = execute(shared_world(swap_neighbors=True))
    renamed,_ = execute(shared_world(names=('left','middle','right')))
    reversed_storage,reversed_state = execute(shared_world(reverse_storage=True))
    # Storage iteration order is not an admission rule. Initial root display
    # order may differ, but every causal event and the complete state agree.
    exact = raw['exact_events']==fast['exact_events'] and state==folded_state
    checks = dict(no_initial_composite=raw['initial_composites']==0,
        two_actual_confirmations=[r['confirms_previous'] for r in raw['mutual_closures']]==[False,True,False,True],
        discovered_return_lengths=[r['observed_return_contacts'] for r in raw['formations']]==[12,18],
        no_open_debts=all(not r['own_debts'] and r['waiting_departure'] is None for r in raw['formations']),
        conserves_participants=raw['participants_conserved'] and fast['participants_conserved'],
        formed_whole_acts=raw['whole_restored'] and raw['whole_return_contacts']==18,
        detailed_equals_folded=exact,
        partial_phase_requires_new_confirmation=shifted['formations'][0]['after_contacts']==35,
        actual_neighbor_selects_group=reordered['formations'][0]['members']==('A','C') and
                                      reordered['formations'][0]['observed_return_contacts']==10,
        names_do_not_select_groups=[r['observed_return_contacts'] for r in renamed['formations']]==[12,18],
        storage_order_does_not_select_groups=raw['exact_events']==reversed_storage['exact_events'] and state==reversed_state)
    return dict(passed=all(checks.values()),checks=checks,
        pair_contacts=raw['formations'][0]['observed_return_contacts'],
        whole_contacts=raw['whole_return_contacts'],folded_driver_calls=fast['whole_return_calls'],
        pair_restored=all(r['restored'] for r in raw['mutual_closures'][:2]),
        whole_restored=raw['whole_restored'],pair_inventory_conserved=raw['participants_conserved'],
        whole_inventory_conserved=fast['participants_conserved'],
        first_return_owners=raw['first_return_owners'],detailed_equals_folded=exact,
        detailed=raw,folded=fast,phase_control=shifted,neighbor_control=reordered,
        renamed_control=renamed,
        scope=dict(initial_individual_periods_and_outward_links_given=True,
            manually_assigned_composites=False,confirmation_holds_outward_continuation=True,
            two_matching_closed_returns_are_explicit_rule=True,
            universal_assembly_or_geometry_derived=False))
