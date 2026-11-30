"""Causal calibration of owned-return inertia and live multi-body exchange."""
from fractions import Fraction
from .incidence_body import IncidenceBody
from itertools import permutations

from .return_geometry import ContactGraph, exchange_address, contact_return_orbit
from .return_particles import ReturnParticles, run
from .return_work import measured_orbit_response


def calibration_graph(length=192, width=5):
    # A finite laboratory of actual mediator participations. No area law is
    # inferred from this narrow calibration geometry.
    addresses = tuple((x,-x,y,-y) for x in range(-8,length+1) for y in range(width))
    labels = {x:i for i,x in enumerate(addresses)}
    neighbors = tuple(tuple(labels[q] for p in permutations(range(4),2)
                            if (q:=exchange_address(a,*p)) in labels) for a in addresses)
    return ContactGraph(addresses,neighbors,tuple(abs(a[0])+a[2] for a in addresses),
                        frozenset(i for i,a in enumerate(addresses) if a[0] in (-8,length) or a[2] in (0,width-1)))


def mass_trial(*, window=64, folded=True, order='fifo', native=True, reference_cores=1):
    graph = calibration_graph()
    places={name:graph.locate(address) for name,address in {
        'A':(0,0,1,-1), 'D':(0,0,3,-3), 'B':(-2,2,0,0), 'C':(-4,4,2,-2),'R1':(-6,6,1,-1),'R2':(-8,8,4,-4)}.items()}
    world = ReturnParticles(graph,places,reference_returns=window,prepare_returns=32,
        cores={'A':1,'D':1,'B':4,'C':reference_cores,'R1':1,'R2':1}, field=False,folded=folded,
        order=order,native=native,observe_work=True,
        radial_rings={'A':('11','11'),'D':('11','00'),'B':('11','11'),'C':('11','11')},
        impacts={'B':(('D',(1,0)),('D',(0,1)),('A',(1,0)),('D',(1,0)))})
    report = run(world,event_budget=12_000_000)
    readings={r['period']:r for r in report['clocks']['readings']}
    # Each reference phase below is a cut of C's own named orbit. Two echo
    # routes remove their common endpoint receipt offset.
    c_word=world.bodies['C'].retention_reading()['energy_units']
    calibration=IncidenceBody.make('C',cores=reference_cores)
    calibration.enable_radial_return(('11','11'))
    c_return=0
    while True:
        c_return+=1
        if calibration.advance()=='return':break
    echo=[]
    for name in ('R1','R2'):
        r=readings[name]
        phase_values={p for _,p in r['reply_reference_cuts'][0]}
        if len(phase_values)!=1:raise ValueError('Reference does not have one settled return period')
        elapsed=c_return*(r['replies_at_reference'][0]-report['clocks']['sent_at_own_returns']['begin'])+phase_values.pop()
        echo.append((2*(len(r['begin']['path'])-1),elapsed))
    speed=Fraction(c_return*(echo[1][0]-echo[0][0]),echo[1][1]-echo[0][1])
    rows=[]
    for name in ('A','D'):
        reading=next(r for r in report['clocks']['readings'] if r['period']==name)
        before,after=reading['begin'],reading['end']
        dx=after['site'][0]-before['site'][0]
        bounds=reading['reference_interval_bounds']
        w0=before['work_reading']['retention'];w1=after['work_reading']['retention']
        delta=after['return_orbits']['directed'][0]['microsteps']-before['return_orbits']['directed'][0]['microsteps']
        u=before['return_orbits']['directed'][0]['incidences']
        # Phase fractions are observations of the retained cut, never positions.
        phase_velocity=Fraction(delta,2*u*window)
        rows.append(dict(period=name,rest_word=w0['energy_units']-1,
            full_L=w1['retained_incidence'],orbit_incidents=u,actual_displacement=dx,
            delivered_window=window,velocity_on_delivered_marks=str(Fraction(dx,window)),
            phase_resolved_velocity_on_marks=str(phase_velocity),
            inertial_response_on_marks=str(1/phase_velocity),
            velocity_interval=[str(Fraction(dx,bounds[1])),str(Fraction(dx,bounds[0]))],
            mass_interval=[str(Fraction(bounds[0],dx)),str(Fraction(bounds[1],dx))],
            own_returns=reading['own_returns'],reference_interval_bounds=bounds,
            directed_microsteps=delta,reading=reading,
            measured=measured_orbit_response(reading,window,speed)))
    return dict(rows=rows,result=report,signal_speed=str(speed),echo=echo,
        measured_reference_return=c_return,predicted_reference_return=4*c_word)


def coupled_trial(*, bodies=2, phase=0, window=32, order='fifo', folded=True, native=True):
    graph=contact_return_orbit(5)
    addresses={'A':(-1,1,0,0),'B':(1,-1,0,0),'C':(0,0,-4,4)}
    if bodies==3:addresses['D']=(0,1,-1,0)
    places={n:graph.locate(p) for n,p in addresses.items()}
    world=ReturnParticles(graph,places,reference_returns=window,
        cores={n:1 for n in places},phases={'B':phase},
        order=order,folded=folded,native=native)
    result=run(world,event_budget=8_000_000)
    return result


def distant_trial(distance, *, window=128, cores=None, phases=None, source_rule='body_return',
                  event_budget=50_000_000):
    graph=contact_return_orbit(distance+3)
    places={n:graph.locate(p) for n,p in {
        'A':(0,0,0,0),'B':(distance,-distance,0,0),'C':(0,0,-distance-2,distance+2)}.items()}
    world=ReturnParticles(graph,places,reference_returns=window,
        cores=cores,phases=phases,motion=False,source_rule=source_rule)
    initial_words={name:len(body.owned_word()) for name,body in world.bodies.items()}
    result=run(world,event_budget=event_budget)
    if world.movements or world.locations()!=places:
        raise AssertionError('A fixed-source trial must preserve every body location')
    snapshots={r['period']:r for r in result['clocks']['readings']}
    rows=[]
    for name,p in (('A',(1,0)),('B',(0,1))):
        body=world.bodies[name]
        from .return_work import endpoint_incidence
        toward=body.closed_ports
        reading=snapshots.get(name)
        def inward_input(mark):
            return sum((Fraction(n*endpoint_incidence(port,p),2)
                for source,port,n in mark['received_directions']
                if source==('B' if name=='A' else 'A')),Fraction())
        measured=None if reading is None else dict(
            source_emissions=reading['end']['source_emissions']-reading['begin']['source_emissions'],
            partner_inward_input=str(inward_input(reading['end'])-inward_input(reading['begin'])),
            reference_interval_bounds=reading['reference_interval_bounds'])
        rows.append(dict(body=name,distance=distance,initial_rest_word=initial_words[name],
            within_delivered_marks=measured,
            inward_completed_transfers=str(sum((Fraction(v*endpoint_incidence(port,p),2) for port,v in toward.items()),Fraction())),
            inward_pending_transfers=str(sum((Fraction(endpoint_incidence(g.port,p),2) for g in body.transport_waiting.values()),Fraction())),
            inward_received_from_partner=str(sum((Fraction(v*endpoint_incidence(port,p),2)
                for (target,source,port),v in world.received_directions.items()
                if target==name and source==('B' if name=='A' else 'A')),Fraction())),
            retention=body.retention_reading(),own_returns=snapshots.get(name,{}).get('own_returns')))
    return dict(rows=rows,result=result,positions_fixed=True,
        scope='fixed positions; incoming directional participations and pending transfer claims, not a measured mechanical force')
