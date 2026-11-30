"""Reproduce the discrete two/three-body and causal clock experiment."""
import argparse
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path

from .period_body import Body, isolated_returns
from .return_geometry import contact_return_orbit, growth_observation, returned_flux
from .return_particles import DirectReturnParticles as ReturnParticles, run
from .period_fabric import PeriodFabric
from .work_experiment import work_experiment
from .collective_experiment import collective_experiment
from .radial_experiment import radial_experiment
from .incidence_experiment import mass_trial, coupled_trial

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT/'checks/evidence/periodic-executor'


def manifest():
    paths = [ROOT/'physics'/name for name in (
        'period_body.py','causal_ports.py','clock_comparison.py','return_particles.py',
        'return_geometry.py','period_fabric.py','native_ports.py','native_ports.c','return_work.py',
        'collective_period.py','collective_experiment.py','work_experiment.py','run_contact_gravity.py',
        'contact_motion.py','return_weave.py','spatial_energy.py','radial_experiment.py',
        'incidence_returns.py','incidence_body.py','incidence_experiment.py','run_incidence.py')]
    return {str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest() for p in paths}


def pair(*, phase=0, order='fifo', folded=True, field=True, reference='C', window=64, radius=6):
    graph = contact_return_orbit(radius)
    placements={name:graph.locate(address) for name,address in
        {'A':(-1,1,0,0),'B':(1,-1,0,0),'C':(0,0,1-radius,radius-1)}.items()}
    world=ReturnParticles(graph,placements,reference=reference,reference_returns=window,
        phases={'B':phase},cores={name:8 for name in placements},order=order,folded=folded,field=field)
    return graph,world,run(world)


def causal_observation(report):
    """Compare causal endpoints; independent host events may interleave."""
    readings={r['period']:r for r in report['clocks']['readings']}
    movements={name:[event for event in report['movements'] if event['body']==name
                    and event['own_returns']<=reading['end']['returns']]
               for name,reading in readings.items()}
    signals=sorted(report['signals'],key=lambda e:(e['kind'],e['source'],e['target'],e['label']))
    return dict(clocks=report['clocks'],movements=movements,signals=signals,meetings=report['meetings'])


def first_approach(graph,world,report):
    before=graph.separation(world.initial_sites['A'],world.initial_sites['B'])
    first={name:next((m for m in report['movements'] if m['body']==name),None) for name in ('A','B')}
    return all(first.values()) and all(graph.separation(first[name]['after'],world.initial_sites[other])<before
                                      for name,other in (('A','B'),('B','A')))


def flux_experiment():
    graph=contact_return_orbit(16)
    growth=growth_observation(graph)
    coarse=PeriodFabric(graph).returned(4096)
    fine=PeriodFabric(graph).returned(65536)
    flux=list(map(Fraction,fine['mean_flux']))
    difference=list(map(Fraction,fine['mean_neighbor_difference']))
    potential=list(map(Fraction,fine['mean_holding']))
    # The comparison is an observation, never an input to the transitions.
    error=max(abs(float(a/b)-1) for a,b in zip(difference,flux))
    coarse_error=max(abs(float(Fraction(a)/Fraction(b))-1)
                     for a,b in zip(coarse['mean_neighbor_difference'],coarse['mean_flux']))
    inner=range(4,12)
    x=[1/r for r in inner]
    y=[float(potential[r]) for r in inner]
    xm,ym=sum(x)/len(x),sum(y)/len(y)
    coefficient=sum((a-xm)*(b-ym) for a,b in zip(x,y))/sum((a-xm)**2 for a in x)
    offset=ym-coefficient*xm
    residual=max(abs(b-coefficient*a-offset) for a,b in zip(x,y))/(max(y)-min(y))
    return dict(growth=growth,coarse=coarse,fine=fine,
                neighbor_difference_relative_error=error,coarse_difference_error=coarse_error,
                inverse_distance_observation=dict(coefficient=coefficient,cut_offset=offset,
                    relative_residual=residual,shells=list(inner)))


def mass_experiment():
    graph=contact_return_orbit(6)
    placements={n:graph.locate(x) for n,x in {'A':(0,0,0,0),'D':(0,-2,2,0),'C':(0,0,-5,5)}.items()}
    rows=[]
    for mass in (4,8,16):
        world=ReturnParticles(graph,placements,reference_returns=16,cores={'A':mass,'D':16,'C':8},
                              field=False,impacts={'D':(('A',(1,0)),)})
        report=run(world)
        read=next(r for r in report['clocks']['readings'] if r['period']=='A')
        distance=graph.separation(graph.locate(read['begin']['site']),graph.locate(read['end']['site']))
        residue=read['end']['gate_residues']['1>0']-read['begin']['gate_residues']['1>0']
        passages=read['end']['transport_passages']['1>0']-read['begin']['transport_passages']['1>0']
        pending=read['end']['pending_transfers'].count((1,0))-read['begin']['pending_transfers'].count((1,0))
        rows.append(dict(retained_children=mass,retained_participants=5*mass,
                         closed_return_contacts=8*mass,impulse_continuations=1,
                         measured_displacement=distance,own_returns=read['own_returns'],
                         residue_change=residue,half_return_passages=passages,pending_transfer_change=pending,
                         exact_transport_balance=2*mass*(distance+pending)+residue==passages,
                         result=report))
    return rows


def experiment():
    checks={}
    before=manifest()
    flux=flux_experiment()
    checks['four_contact_conservation_and_cubic_growth']=flux['growth']['conserved'] and flux['growth']['growth_degree']==3
    checks['exact_inverse_square_shell_flux']=all(value==65536 for value in flux['fine']['cut_net_crossings'])
    checks['neighbor_difference_converges_to_flux']=(flux['neighbor_difference_relative_error']<.003
                                                     and flux['neighbor_difference_relative_error']<flux['coarse_difference_error'])
    checks['holding_inverse_distance_observation']=flux['inverse_distance_observation']['relative_residual']<.025
    checks['finite_causal_paths']=flux['fine']['first_arrivals_respect_contacts']
    checks['branched_source_and_mediator_identities_return']=flux['fine']['source_closed'] and flux['fine']['participants_conserved']
    print('contact growth and returned flux',checks,flush=True)
    phases=[]
    for phase in (0,2,4):
        graph,world,report=pair(phase=phase)
        report['initial_phase_cut']=phase
        report['first_transfer_approaches']=first_approach(graph,world,report)
        phases.append(report)
        print('phase',phase,'distance',report['pair_distances']['A:B'],
              'returns',[r['own_returns'] for r in report['clocks']['readings']],flush=True)
    checks['all_initial_phases_approach']=all(r['first_transfer_approaches'] for r in phases)
    checks['coherent_capture']=bool(phases[0]['common_returns']) and phases[0]['pair_distances']['A:B']==0
    checks['quarter_and_opposite_rebound']=all(r['meetings'][0]['outcome']=='exchange_open_continuations'
        and r['pair_distances']['A:B']>2 for r in phases[1:])
    checks['causally_resolved_clock_slowing']=all(r['own_returns']<r['reference_interval_bounds'][0]
                                               for r in phases[0]['clocks']['readings'])
    graph=contact_return_orbit(7)
    placements={name:graph.locate(address) for name,address in
        {'A':(1,-1,0,0),'B':(0,1,-1,0),'D':(-1,0,1,0),'C':(-2,-2,-2,6)}.items()}
    triple=run(ReturnParticles(graph,placements,reference_returns=64,cores={n:8 for n in placements}))
    checks['three_interacting_bodies']=all(triple['pair_distances'][key]==0 for key in ('A:B','A:D','B:D'))
    checks['three_child_common_return']=triple['common_returns'].get('A+B+D',0)>0
    print('three bodies',[r['own_returns'] for r in triple['clocks']['readings']],flush=True)
    _,_,quiet=pair(field=False)
    checks['no_spontaneous_motion']=not quiet['movements'] and all(r['own_returns']==64 for r in quiet['clocks']['readings'])
    variants=[]
    for order,folded in (('fifo',False),('fifo',True),('reverse',True),('random',True)):
        _,_,report=pair(order=order,folded=folded,radius=5,window=48)
        variants.append(report)
    baseline=causal_observation(variants[0])
    checks['literal_and_folded_same_causal_result']=baseline==causal_observation(variants[1])
    checks['independent_event_orders_agree']=all(baseline==causal_observation(r) for r in variants[2:])
    checks['folded_internal_repetitions_removed']=sum(variants[0]['evaluated_body_contacts'].values())==8*sum(variants[1]['evaluated_body_contacts'].values())
    isolated=Body.make('isolated',cores=8)
    detailed=isolated_returns(isolated,1000)
    folded=isolated_returns(isolated,1000,folded=True)
    checks['isolated_complete_return_fold']=detailed['state']==folded['state'] and folded['executed_contacts']==0
    mass=mass_experiment()
    work=work_experiment()
    checks.update(work['checks'])
    collective=collective_experiment()
    checks.update(collective['checks'])
    checks['operational_inertia_and_residue']=all(row['exact_transport_balance'] for row in mass)
    checks['larger_retained_body_smaller_impulse_response']=all(a['measured_displacement']>b['measured_displacement']
                                                                             for a,b in zip(mass,mass[1:]))
    _,_,other_observer=pair(field=False,reference='A',window=16)
    checks['ordinary_reference_can_change']=all(r['own_returns']==16 for r in other_observer['clocks']['readings'])
    all_cases=[*phases,triple,quiet,*variants,other_observer,*[m['result'] for m in mass],
               *[case['result'] for case in work['cases']],collective['result']]
    checks['all_causal_protocols_complete']=all(r['clocks']['completed'] and not r['budget_exhausted'] for r in all_cases)
    checks['all_participant_identities_conserved']=all(r['participants_conserved'] for r in all_cases)
    checks['positive_participation_balance']=all(r['positive_participation_balance']['identities_conserved'] and
        r['positive_participation_balance']['total']==r['positive_participation_balance']['initial'] for r in all_cases)
    checks['all_directed_exchange_balances']=all(r['directed_exchange_charge']==[0]*4 for r in all_cases)
    checks['radiation_reaches_other_participations']=phases[0]['radiation_reached_cut']>0
    checks['all_signal_paths_are_local']=all(all(a==b or graph_for_case.adjacent(a,b)
        for a,b in zip(signal['path'],signal['path'][1:]))
        for case,graph_for_case in [(r,contact_return_orbit(6)) for r in phases]
        for signal in case['signals'])
    radial=radial_experiment()
    checks.update({f'radial_{name}':passed for name,passed in radial['checks'].items()})
    incidence_mass=mass_trial(window=32)
    incidence_pair=coupled_trial(window=32)
    checks['named_orbit_causal_mass']= [r['measured']['inertial_mass'] for r in incidence_mass['rows']]==['1','3/2']
    checks['named_orbit_participants_conserved']=incidence_mass['result']['participants_conserved'] and incidence_pair['participants_conserved']
    checks['named_orbit_causal_protocol_completed']=incidence_pair['clocks']['completed']
    after=manifest()
    if before!=after:
        raise RuntimeError('Executor sources changed during the experiment')
    return dict(passed=all(checks.values()),checks=checks,source_sha256=before,
        source_sha256_after=after,geometry=flux,pair_phases=phases,triple=triple,quiet=quiet,
        scheduling_and_folding=variants,isolated_folding={k:v for k,v in folded.items() if k!='state'},
        inertia=mass,work=work,collective=collective,other_observer=other_observer,radial_return=radial,
        incidence_return=dict(mass=incidence_mass,pair=incidence_pair),
        scope=dict(executor='Owned local return words and causal FIFO encounters; integer contact addresses',
            primary_contact='incidence_return; radial_return and earlier direct pair/pressure/work cases are preserved comparisons',
            isotropic_source='All 24 permutations of four contact channels are retained as distinct port periods',
            clock='Complete tagged return, sampled on received marks in one run',
            force='Incoming pair occupies a boundary participation; its resident pair continues the actual return; the incoming pair opens into retained and outgoing participants',
            conserved='Tagged participants, positive participation count across closed/directed/outgoing/returning ownership, and signed four-channel charge',
            work='Two owned half returns around midpoint admission give counted impulse/passage work and phase-resolved acceleration',
            still_unproved=['Global conserved mechanical measure covering rest, kinetic, binding and outgoing work; fixed energy per stock participant is incompatible with counted work',
                'Universal inertial/gravitating mass equality and E=m*c^2 in this executor',
                'Inverse-square acceleration of moving bodies across scale and source organizations',
                'Observer-independent universal limiting speed; only causal contact paths and changed-reference controls checked'],
            inverse_power_scope='Measured shell flux, rotor residence and neighbor difference; not a theorem for every moving-body trajectory'))


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,default=OUT/'results.json')
    args=parser.parse_args()
    report=experiment()
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
    for name,passed in report['checks'].items():
        print('PASS' if passed else 'FAIL',name,flush=True)
    return 0 if report['passed'] else 1


if __name__=='__main__':
    raise SystemExit(main())
