"""Acceleration and work read from actual admitted and transported returns."""
from fractions import Fraction

from .return_geometry import contact_return_orbit
from .return_particles import DirectReturnParticles as ReturnParticles, run


def controlled_work(*, children=32, brake=False, observe=True, native=True):
    graph=contact_return_orbit(8)
    places={n:graph.locate(x) for n,x in
            {'A':(0,0,0,0),'B':(0,-2,2,0),'C':(0,0,-7,7)}.items()}
    program=[('A',(1,0))]*4+([('A',(0,1))]*4 if brake else [])
    world=ReturnParticles(graph,places,reference_returns=24,
        cores={'A':children,'B':64,'C':8},field=False,impacts={'B':program},
        observe_work=observe,native=native)
    report=run(world)
    return world,report


def transport_reading(reading,children,reference_window):
    """Use only the two local readouts carried back to C."""
    begin,end=reading['begin'],reading['end']
    displacement=[b-a for a,b in zip(begin['site'],end['site'])]
    residue=[0]*4
    passages=[0]*4
    pending=[0]*4
    for label in begin['transport_passages']:
        a,b=map(int,label.split('>'))
        count=end['transport_passages'][label]-begin['transport_passages'][label]
        phase=end['gate_residues'][label]-begin['gate_residues'][label]
        waiting=end['pending_transfers'].count((a,b))-begin['pending_transfers'].count((a,b))
        for vector,amount in ((passages,count),(residue,phase),(pending,waiting)):
            vector[a]-=amount;vector[b]+=amount
    exact=[2*children*(d+p)+r for d,p,r in zip(displacement,pending,residue)]==passages
    return dict(address_change=displacement,half_return_passages=passages,
        gate_phase_change=residue,pending_change=pending,exact_transport_balance=exact,
        phase_resolved_displacement=[str(Fraction(x,2*children)) for x in passages],
        velocity_per_reference_return=[str(Fraction(x,2*children*reference_window)) for x in passages],
        own_to_reference_count_ratio=str(Fraction(reading['own_returns'],reference_window)),
        causal_interval_bounds=reading['reference_interval_bounds'])


def work_experiment():
    cases=[]
    for children,brake in ((32,False),(64,False),(32,True)):
        world,report=controlled_work(children=children,brake=brake)
        journal=report['return_work']
        changes=[r for r in journal['rows'] if r['body']=='A' and any(r['received_impulse'])]
        reading=next(r for r in report['clocks']['readings'] if r['period']=='A')
        acceleration=all([children*(Fraction(b)-Fraction(a)) for a,b in
                          zip(r['velocity_before'],r['velocity_after'])]==r['received_impulse'] for r in changes)
        cases.append(dict(children=children,brake=brake,admissions=changes,
            counted_work=journal['work_by_body']['A'],exact_impulse_acceleration=acceleration,
            transport=transport_reading(reading,children,report['clocks']['reference_window']),result=report))
    observed,observed_report=controlled_work()
    silent,silent_report=controlled_work(observe=False)
    passive=(observed_report['movements']==silent_report['movements'] and
             observed.returns==silent.returns and observed.network.snapshot()==silent.network.snapshot() and
             all(observed.bodies[n].state()==silent.bodies[n].state() for n in observed.bodies))
    checks=dict(
        four_actual_admissions=all(len(c['admissions'])==(8 if c['brake'] else 4) for c in cases),
        impulse_acceleration_from_retained_returns=all(c['exact_impulse_acceleration'] for c in cases),
        actual_gate_and_carried_readouts_agree=all(c['transport']['exact_transport_balance'] for c in cases),
        odd_passages_give_quadratic_work=[r['paired_incidences']//2 for r in cases[0]['admissions']]==[1,3,5,7],
        reverse_impulses_return_work_to_zero=Fraction(cases[2]['counted_work'])==0,
        same_impulse_twice_children_half_work=Fraction(cases[0]['counted_work'])==2*Fraction(cases[1]['counted_work'])==Fraction(1,4),
        work_observer_does_not_drive_physics=passive,
        every_work_comparison_exact=all(c['result']['return_work']['every_closed_comparison_agrees'] for c in cases))
    return dict(checks=checks,cases=cases,
        scope='Owned impact participants, local midpoint admission, two actual child passages; C receives both clock/work readouts')
