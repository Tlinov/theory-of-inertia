"""Reproduce the named-return mechanism, its measured inertia and its limits."""
from fractions import Fraction
from hashlib import sha256
import json
import gzip
from pathlib import Path

from .incidence_body import IncidenceBody, private_returns
from .incidence_returns import IncidenceOrbit, Participation
from .incidence_experiment import mass_trial, coupled_trial, distant_trial
from .period_body import OpenReturn
from .period_fabric import PeriodFabric
from .return_geometry import contact_return_orbit,growth_observation

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'checks/evidence/incidence-returns'


def manifest():
    paths=list((ROOT/'physics').glob('*.py'))+[ROOT/'physics/native_ports.c']
    return {str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest() for p in paths}


def assemble(loaded):
    body=IncidenceBody.make('specimen')
    body.enable_radial_return(('11','00') if loaded else ('11','11'))
    trace=[]
    if loaded:
        for i,port in enumerate(((1,0),(0,1))):
            body.radial.admit(OpenReturn(port,'assembly',('assembly',i)))
            body.synchronize()
            while body.radial.busy:
                event=body.radial.advance()
                trace.append(dict(ring=event.ring,before=event.before,after=event.after,
                    emitted=[c.participant for c in event.emitted]))
                assert not body.accept_radial_release(event.emitted)
    return body,trace


def structure_trials():
    rows=[]
    for loaded in (False,True):
        body,trace=assemble(loaded)
        reading=body.retention_reading()
        literal=private_returns(body,257)
        folded=private_returns(body,257,folded=True)
        rows.append(dict(loaded=loaded,assembly=trace,reading=reading,literal=literal,folded=folded,
            gate_lengths=sorted({o.reading()['incidences'] for o in body.held_orbits.values()})))
    body,_=assemble(True)
    private_returns(body,1)
    before=body.retention_reading()
    outgoing=body.release_bound()
    microsteps=0
    for c in outgoing:
        for debt in c.debts:
            while not debt.complete:debt.advance();microsteps+=1
            debt.acknowledge()
    while body.advance()!='return':pass
    private_returns(body,1)
    # The first complete return may remove retired claims at its seam.
    after=body.retention_reading()
    return rows,dict(before=before,after=after,outgoing=[c.participant for c in outgoing],
        returned_debt_microsteps=microsteps,
        positive_count_balanced=before['energy_units']==after['energy_units']+len(outgoing))


def comparison_flux():
    graph=contact_return_orbit(10)
    report=PeriodFabric(graph).returned(32768)
    growth=growth_observation(graph)
    # This is the fixed full A3 fabric comparison. Its profile is not injected
    # into a body's gate or relabelled a derived dynamical force.
    cuts=growth['cuts']
    second=[c-2*b+a for a,b,c in zip(cuts,cuts[1:],cuts[2:])]
    radii=list(range(3,8));x=[Fraction(1,r) for r in radii]
    y=[Fraction(report['mean_holding'][r]) for r in radii]
    xm,ym=sum(x)/len(x),sum(y)/len(y)
    slope=sum((a-xm)*(b-ym) for a,b in zip(x,y))/sum((a-xm)**2 for a in x)
    offset=ym-slope*xm
    error=max(abs(v-slope*u-offset) for u,v in zip(x,y))/(max(y)-min(y))
    return dict(scope='fixed fully enumerated A3 mediator fabric comparison',
        shells=growth['shells'],cuts=cuts,cut_second_differences=second,
        source_closed=report['source_closed'],participants_conserved=report['participants_conserved'],
        cut_net_crossings=report['cut_net_crossings'],mean_flux=report['mean_flux'],
        mean_holding=report['mean_holding'],mean_neighbor_difference=report['mean_neighbor_difference'],
        inverse_distance_relative_residual=float(error))


def experiment(*, variants=True, distant=True):
    structures,disassembly=structure_trials()
    masses=[mass_trial(reference_cores=n) for n in (1,2)]
    pairs=[coupled_trial(phase=p,window=64) for p in (0,2,4)]
    triple=coupled_trial(bodies=3,window=64)
    far=[distant_trial(r,window=256) for r in (2,3,4,6)] if distant else []
    executions=[]
    if variants:
        for order,folded,native in (('fifo',False,False),('fifo',True,True),('reverse',True,False),('random',True,False)):
            r=mass_trial(window=8,order=order,folded=folded,native=native)
            executions.append(dict(order=order,folded=folded,native=native,
                rows=r['rows'],echo=r['echo'],clocks=r['result']['clocks']))
    flux=comparison_flux()
    cases=[*(r['result'] for r in masses),*pairs,triple,*(r['result'] for r in far)]
    checks=dict(
        rest_depth_and_gate_from_same_owned_word=all(
            s['literal']['return_depth']==4*s['reading']['energy_units'] and
            s['gate_lengths']==[2*s['reading']['energy_units']] for s in structures),
        literal_and_private_fold_equal=all(s['literal']['identical_complete_state'] and
            s['folded']['identical_complete_state'] and s['literal']['literal_contacts']==s['folded']['literal_contacts']
            and s['folded']['evaluated_contacts']<s['literal']['evaluated_contacts'] for s in structures),
        assembly_disassembly_count=disassembly['positive_count_balanced'],
        measured_mass_from_delivered_cuts=[r['measured']['inertial_mass'] for m in masses for r in m['rows']]==['1','3/2','1/2','3/4'],
        measured_signal_speed=[m['signal_speed'] for m in masses]==['16','32'],
        measured_reference_matches_structural_prediction=all(m['measured_reference_return']==m['predicted_reference_return'] for m in masses),
        every_live_inventory_conserved=all(r['participants_conserved'] and r['directed_exchange_charge']==[0]*4 for r in cases),
        every_causal_comparison_completed=all(r['clocks']['completed'] and not r['budget_exhausted'] for r in cases),
        fixed_source_positions_preserved=all(r['positions_fixed'] for r in far),
        every_transfer_has_named_closed_cut=all('continuation' in m and m['returned_cut'] for r in pairs+[triple] for m in r['movements']),
        independent_event_orders_equal=not executions or all(
            (r['rows'],r['echo'],r['clocks'])==(executions[0]['rows'],executions[0]['echo'],executions[0]['clocks']) for r in executions),
        comparison_shell_flux_conserved=all(n==32768 for n in flux['cut_net_crossings']),
        comparison_cut_area_quadratic=len(set(flux['cut_second_differences']))==1)
    energy=[]
    for trial in masses:
        c=Fraction(trial['signal_speed'])
        for row in trial['rows']:
            m=Fraction(row['measured']['inertial_mass'])
            energy.append(dict(reference_return=trial['measured_reference_return'],period=row['period'],
                retained_count=row['rest_word'],inertial_mass=str(m),signal_speed=str(c),
                mass_times_signal_speed_squared=str(m*c*c),
                count_equals_mass_times_c_squared=Fraction(row['rest_word'])==m*c*c))
    return dict(checks=checks,mechanism_verified=all(checks.values()),requested_program_complete=False,
        structures=structures,disassembly=disassembly,mass_trials=masses,
        pair_phases=pairs,triple=triple,far_controls=far,execution_variants=executions,
        comparison_flux=flux,energy_calibration=energy,
        scientific_status=dict(named_gate_and_rest_inertia='proved and executed under the stated incidence organization',
            conserved_positive_measure='actual participant ownership; it does not select mechanical energy',
            rest_energy_mass_equivalence='not derived; a separate work/energy calibration is required',
            universal_attraction='not derived; fixed-source incoming responses are reported separately from mechanical force',
            three_dimensional_inverse_square_force='not derived; quadratic shell flux is a separate fabric control',
            phase_capture='not implemented in the incidence body; incomplete return cuts are preserved at encounters',
            independent_subject_review='not performed'))


def compact_world(result):
    return dict(clocks=[dict(period=r['period'],own_returns=r['own_returns'],
            reference_interval_bounds=r['reference_interval_bounds']) for r in result['clocks']['readings']],
        clock_protocol_complete=result['clocks']['completed'],reference_window=result['clocks']['reference_window'],
        initial_sites=result['initial_sites'],sites=result['sites'],pair_distances=result['pair_distances'],
        movements=len(result['movements']),first_movements=result['movements'][:6],
        meetings=result['meetings'][:6],participants_conserved=result['participants_conserved'],
        directed_charge=result['directed_exchange_charge'],balance=result['positive_participation_balance'],
        radiation_emitted=result['radiation_emitted'],radiation_reached_cut=result['radiation_reached_cut'],
        retention=result['retention'],budget_exhausted=result['budget_exhausted'])


def save_experiment(result, before):
    OUT.mkdir(parents=True,exist_ok=True)
    if before!=manifest():raise RuntimeError('Source changed during the experiment')
    raw=json.dumps(result,ensure_ascii=False,separators=(',',':')).encode()
    trace=OUT/'trace.json.gz'
    trace.write_bytes(gzip.compress(raw,mtime=0))
    summary={k:v for k,v in result.items() if k not in
             ('mass_trials','pair_phases','triple','far_controls','execution_variants')}
    summary['mass_trials']=[dict(signal_speed=t['signal_speed'],echo=t['echo'],
        measured_reference_return=t['measured_reference_return'],predicted_reference_return=t['predicted_reference_return'],
        rows=[{k:v for k,v in r.items() if k!='reading'} for r in t['rows']],
        world=compact_world(t['result'])) for t in result['mass_trials']]
    summary['pair_phases']=[dict(initial_phase=p,**compact_world(r)) for p,r in zip((0,2,4),result['pair_phases'])]
    summary['triple']=compact_world(result['triple'])
    summary['far_controls']=[dict(rows=r['rows'],world=compact_world(r['result']),
        positions_fixed=r['positions_fixed'],scope=r['scope']) for r in result['far_controls']]
    summary['execution_variants']=[{k:r[k] for k in ('order','folded','native')} for r in result['execution_variants']]
    summary['full_trace']=dict(path=str(trace.relative_to(ROOT)),sha256=sha256(trace.read_bytes()).hexdigest())
    summary['source_sha256']=before
    (OUT/'experiment.json').write_text(json.dumps(summary,ensure_ascii=False,indent=2)+'\n')
    return summary


def main():
    before=manifest()
    result=experiment()
    save_experiment(result,before)
    print(json.dumps(dict(checks=result['checks'],science=result['scientific_status']),ensure_ascii=False,indent=2))
    if not result['mechanism_verified']:raise SystemExit(1)


if __name__=='__main__':main()
