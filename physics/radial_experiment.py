"""Receive directed continuations through the body's own youngest ring."""
from .return_geometry import contact_return_orbit
from .return_particles import RadialReturnParticles as ReturnParticles, run


def impact_case(amount, *, rings=('11','00'), folded=True, order='fifo', native=True):
    graph=contact_return_orbit(6)
    places={n:graph.locate(x) for n,x in
        {'A':(0,0,0,0),'B':(0,-2,2,0),'C':(0,0,-5,5)}.items()}
    world=ReturnParticles(graph,places,reference_returns=18,cores={n:8 for n in places},
        field=False,impacts={'B':[('A',(1,0))]*amount},
        radial_rings={n:rings for n in places},folded=folded,order=order,native=native)
    initial={name:body.retention_reading() for name,body in world.bodies.items()}
    result=run(world)
    return dict(arrivals=amount,initial=initial,result=result)


def causal_reading(report):
    return dict(clocks=report['clocks'],retention=report['retention'],
        events={n:[e for e in report['radial_events'] if e['body']==n] for n in report['retention']},
        movements={n:[e for e in report['movements'] if e['body']==n] for n in report['retention']})


def radial_experiment():
    impacts=[impact_case(n) for n in (1,2,5,9)]
    deep=impact_case(3,rings=('11','11','00'))
    released=impact_case(4,rings=('11','11','00'))
    phases=[]
    graph=contact_return_orbit(6)
    positions={'A':(-1,1,0,0),'B':(1,-1,0,0),'C':(0,0,-5,5)}
    sites={n:graph.locate(x) for n,x in positions.items()}
    for phase in (0,2,4):
        world=ReturnParticles(graph,sites,reference_returns=64,cores={n:8 for n in sites},phases={'B':phase})
        report=run(world)
        report['initial_phase_cut']=phase
        report['first_transfer_approaches']=all(
            (event:=next((m for m in report['movements'] if m['body']==n),None)) is not None and
            graph.separation(event['after'],sites[other])<graph.separation(sites[n],sites[other])
            for n,other in (('A','B'),('B','A')))
        phases.append(report)
    graph=contact_return_orbit(7)
    positions={'A':(1,-1,0,0),'B':(0,1,-1,0),'D':(-1,0,1,0),'C':(-2,-2,-2,6)}
    sites={n:graph.locate(x) for n,x in positions.items()}
    triple=run(ReturnParticles(graph,sites,reference_returns=64,cores={n:8 for n in sites}))
    variants=[impact_case(5,folded=f,order=o,native=n)['result'] for f,o,n in
              ((False,'fifo',False),(True,'fifo',False),(True,'fifo',True),
               (True,'reverse',False),(True,'random',False))]
    cases=[*[case['result'] for case in impacts],deep['result'],released['result'],*phases,triple,*variants]
    checks=dict(
        first_front_retained=impacts[0]['result']['retention']['A']['radial_participants']==1 and
            impacts[0]['result']['retention']['A']['open_momentum']==(0,0,0,0) and not impacts[0]['result']['movements'],
        actual_outer_return_releases=impacts[1]['result']['retention']['A']['radial_participants']==0 and
            bool(impacts[1]['result']['movements']),
        receiver_hierarchy_selects_release=deep['result']['retention']['A']['radial_participants']==3 and
            not deep['result']['movements'] and released['result']['retention']['A']['radial_participants']==0 and
            bool(released['result']['movements']),
        rest_incidence_changes=all(case['result']['retention']['A']['retained_incidence']>
            case['initial']['A']['retained_incidence'] for case in impacts),
        full_nonelastic_word_balance=all(e['balance']['balance'] for r in cases for e in r['radial_events']),
        radial_and_open_identities_conserved=all(r['participants_conserved'] for r in cases),
        directed_charge_conserved=all(r['directed_exchange_charge']==[0]*4 for r in cases),
        causal_clock_protocols_complete=all(r['clocks']['completed'] and not r['budget_exhausted'] for r in cases),
        all_three_phases_approach=all(r['first_transfer_approaches'] for r in phases),
        phase_zero_common_return=phases[0]['pair_distances']['A:B']==0 and bool(phases[0]['common_returns']),
        shifted_phases_exchange_and_separate=all(r['meetings'] and r['meetings'][0]['outcome']=='exchange_open_continuations'
            and r['pair_distances']['A:B']>2 for r in phases[1:]),
        causal_clock_slowing=all(r['own_returns']<r['reference_interval_bounds'][0] for r in phases[0]['clocks']['readings']),
        three_periods_continue=all(triple['pair_distances'][p]==0 for p in ('A:B','A:D','B:D')) and
            triple['common_returns'].get('A+B+D',0)>0,
        detailed_folded_native_and_orders=all(causal_reading(r)==causal_reading(variants[0]) for r in variants[1:]))
    return dict(passed=all(checks.values()),checks=checks,impacts=impacts,
        deep_hold=deep,deep_release=released,pair_phases=phases,triple=triple,execution_variants=variants,
        scope=dict(admission='Youngest receiver ring; turnOver(X/Y)=Y/flip(X); an older BB retains the front',
            initial_radial_organization='AA,BB; deep control AA,AA,BB',
            emitted_ownership='All arrived continuations are retained until the enclosing return, then resume in order',
            W='Length of the actual contact-inventory word plus its adopted continuations',
            J='Sum of oriented endpoints, including radially retained continuations; open J is reported separately',
            L='Pairwise unshared return incidences of that owned word; no fixed E0',
            balance='Word accounting includes Delta L and source/transit/outgoing ownership',
            universal_mechanical_energy_calibrated=False,gravity_potential_derived=False,
            base_transport_gate='Existing child-return gate; conversion of L into inertial response is not assumed',
            no_external_clock_or_sender_scale=True))
