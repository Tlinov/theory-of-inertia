"""Reproduce conservative energy exchanges and a causal radar clock reading."""
import argparse
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path

from .energy_period import EnergyPeriod,ReturnUnit,capture
from .energy_observer import reading,encounter
from .energy_network import EnergyNetwork

ROOT=Path(__file__).resolve().parents[1]


def manifest():
    names=('energy_period.py','energy_observer.py','energy_network.py','run_energy_returns.py','return_weave.py',
           'spatial_energy.py','return_work.py','contact_motion.py',
           'period_body.py','causal_ports.py','native_ports.py','native_ports.c',
           'period_fabric.py','return_geometry.py')
    return {f'physics/{name}':sha256((ROOT/'physics'/name).read_bytes()).hexdigest() for name in names}


def ledger(bodies,radiation):
    readings=[reading(body) for body in bodies]
    if any(row['rest_energy'] is None for row in readings):
        raise ValueError('This exact rational receipt requires square retained rectangles')
    return dict(retention=sum(row['rest_energy'] for row in readings),
        movement=sum(row['kinetic_energy'] for row in readings),radiation=radiation,
        total=sum(row['energy_units'] for row in readings)+radiation)


def causal_case(sources):
    periods={n:EnergyPeriod.make(n,a,b) for n,a,b in [('A',12,12),('D',8,2),('C',12,12)]}
    positions={'A':0,'D':-30,'C':-80};programs={'D':[('A',1,6)]}
    if sources==2:
        periods['E']=EnergyPeriod.make('E',8,2);positions['E']=-60;programs['E']=[('A',1,6)]
    before=ledger(periods.values(),0)
    world=EnergyNetwork(periods,positions,window=32,radius=2000*sources,programs=programs)
    result=world.run()
    for event in result['exchanges']:
        words=[]
        for own_return in (event['at_return']-1,event['at_return']):
            steps=[m for m in result['movements'] if m['body']==event['body'] and m['own_return']==own_return]
            if not steps or not steps[-1]['complete']:
                raise AssertionError('Work comparison did not complete both actual return words')
            words.append(dict(passages=len(steps),directed=sum(m['direction'] for m in steps)))
        work=Fraction(event['impulse']*sum(w['directed'] for w in words),sum(w['passages'] for w in words))
        event['executed_words']=words;event['executed_word_work']=str(work)
        event['executed_work_matches_transfer']=work==event['transferred_energy']
    retained=sum(len(body.units) for body in world.bodies.values())
    pending=sum(len(units) for body in world.bodies.values() for units in body.pending.values())
    if pending:raise AssertionError('An unprocessed arrival remains outside the retained energy split')
    result['energy_ledger']=dict(before=before,after=ledger(world.bodies.values(),
        result['inventory']['energy_units']-retained))
    result['conditions']=dict(completed=result['completed'],
        no_body_cutoff=not result['body_reached_boundary'],
        identity_conservation=result['inventory']['identities_preserved'],
        mediator_conservation=result['inventory']['mediator_identities_preserved'],
        positive_energy_balance=result['energy_ledger']['before']['total']==result['energy_ledger']['after']['total'],
        momentum_balance=result['inventory']['momentum_units']==result['inventory']['initial_momentum_units'],
        actual_encounters=len(result['exchanges'])==sources,
        work_from_return_words=all(row['work_agrees_with_transfer'] and row['executed_work_matches_transfer']
                                   for row in result['exchanges']))
    return result


def recoil_series():
    body=EnergyPeriod.make('A',12,12);sources=[];outward=[];rows=[]
    for index,direction in enumerate((1,1,-1)):
        source=EnergyPeriod.make('source'+str(index),*((8,2) if direction==1 else (2,8)))
        sources.append(source);incoming=source.emit(direction,6);before=reading(body)
        body.admit(incoming);radiation=body.scatter(direction);outward.extend(radiation)
        rows.append(encounter(before,reading(body),incoming,radiation))
    return dict(encounters=rows,initial_energy=54,final_ledger=ledger([body,*sources],len(outward)),
        returned_to_rest=reading(body)['momentum_units']==0,
        all_work_balances=all(row['work_agrees_with_transfer'] for row in rows),
        outgoing_directions=[unit.direction for unit in outward])


def mass_series():
    results=[]
    for k in (1,2,4,8,12):
        n=k*(k+1);body=EnergyPeriod.make('A',n,n);before=reading(body)
        incoming=[ReturnUnit.make('incident',i,1) for i in range(k+1)]
        body.admit(incoming);outgoing=body.scatter(1);after=reading(body)
        impulse=after['momentum_units'];velocity=Fraction(after['velocity_over_transport'])
        kinetic=after['energy_units']-before['energy_units']
        results.append(dict(k=k,retained_cohort=n,rest_energy=before['energy_units'],
            incoming=k+1,outgoing=len(outgoing),impulse=impulse,velocity=str(velocity),kinetic_energy=kinetic,
            inertial_response=str(Fraction(impulse)/velocity),
            work_inertia=str(Fraction(impulse*impulse,2*kinetic)),
            relative_response_error=str(Fraction(1,2*n)),
            relative_work_error=str(Fraction(1,4*n)),
            energy_identity=after['energy_units']**2-impulse**2==before['energy_units']**2))
    return results


def binding_case():
    a=EnergyPeriod.make('A',4,1);b=EnergyPeriod.make('B',1,4)
    before=ledger((a,b),0);identities={unit.identity for unit in a.units+b.units}
    common,radiation=capture(a,b,(a.positive[0].identity,b.negative[0].identity))
    initial=common.state()
    for _ in range(len(common.units)):common.advance()
    return dict(before=before,after=ledger((common,),len(radiation)),
        common_period_returns=common.state()==initial,
        identity_conservation={u.identity for u in common.units+radiation}==identities,
        outward=[dict(identity=u.identity,direction=u.direction) for u in radiation],
        rule='Explicit common opposite pair is opened at a completed binding return')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',default='checks/evidence/energy-returns/results.json')
    args=parser.parse_args();before=manifest()
    pair=causal_case(1);triple=causal_case(2);recoil=recoil_series();mass=mass_series();binding=binding_case()
    clocks=[next(c for c in case['clocks'] if c['period']=='A') for case in (pair,triple)]
    checks={**{'pair_'+key:value for key,value in pair['conditions'].items()},
            **{'three_'+key:value for key,value in triple['conditions'].items()},
        'pair_radar_clock':clocks[0]['radar_return_ratio']=='12/13',
        'three_radar_clock':clocks[1]['radar_return_ratio']=='4/5',
        'recoil_and_braking_energy':recoil['initial_energy']==recoil['final_ledger']['total'],
        'recoil_and_braking_work':recoil['all_work_balances'] and recoil['returned_to_rest'],
        'measured_inertial_sequence':all(row['energy_identity'] and
            Fraction(row['inertial_response'])==row['rest_energy']+1 and
            Fraction(row['work_inertia'])==row['rest_energy']+Fraction(1,2) for row in mass),
        'binding_energy':binding['before']['total']==binding['after']['total'],
        'binding_period_and_identities':binding['common_period_returns'] and binding['identity_conservation'],
        'source_stability':before==manifest()}
    report=dict(passed=all(checks.values()),checks=checks,source_sha256=before,source_sha256_after=manifest(),
        scope=dict(mechanism='Complete bipartite mutual-return rectangle preserved during elastic rebinding',
            microscopic_contact='Actual five tagged participants and their eight-swap full return',
            dimensional_sector='Collinear; shares the causal mediator executor',
            energy_calibration='One oriented return unit has energy epsilon; c is its local transfer rate',
            clocks='C sends marks K own returns apart; replies are received; midpoint radar convention is explicit',
            conditional_mass_energy_theorem=True,derived_from_four_contacts_alone=False,
            full_three_dimensional_gravity_energy=False,universal_observer_covariance=False),
        pair=pair,three_interacting_periods=triple,recoil_series=recoil,mass_response=mass,binding=binding)
    destination=ROOT/args.output;destination.parent.mkdir(parents=True,exist_ok=True)
    destination.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
    print(('PASS' if report['passed'] else 'FAIL')+f': {len(checks)} energy and causal-clock conditions')
    for name,case in [('pair',pair),('three',triple)]:print(name,case['energy_ledger'])
    if not report['passed']:raise SystemExit(1)


if __name__=='__main__':main()
