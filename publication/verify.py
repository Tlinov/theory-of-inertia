"""Check that the manuscript's measurements belong to the supplied sources.

This reads receipts. It does not claim to rerun their recorded experiments.
"""
from datetime import datetime,timezone
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'publication'
EVIDENCE='checks/evidence/periodic-executor/'
INPUTS={}


def require(condition,message):
    if not condition:raise RuntimeError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def current(relative,expected,base=ROOT):
    path=base/relative
    require(path.is_file(),f'Missing input: {path.relative_to(ROOT)}')
    actual=digest(path)
    require(actual==expected,f'Stale input: {path.relative_to(ROOT)}')
    INPUTS[str(path.relative_to(ROOT))]=actual


def source_map(mapping,base=ROOT):
    for path,value in mapping.items():current(path,value,base)


def read(relative,base=ROOT):
    path=ROOT/relative
    value=json.loads(path.read_text())
    INPUTS[str(path.relative_to(ROOT))]=digest(path)
    for key in ('source_sha256','source_sha256_before','source_sha256_after',
                'source_manifest_after_execution','verification_source_sha256',
                'verification_source_sha256_after','observer_sources','sources',
                'sources_after','control_sources'):
        if key in value:source_map(value[key],base)
    if 'passed' in value:require(value['passed'] is True,f'Failed receipt: {relative}')
    if 'checks' in value:require(all(value['checks'].values()),f'Failed checks: {relative}')
    if 'stages' in value:require(all(s['passed'] for s in value['stages']),f'Failed stages: {relative}')
    require(not value.get('changed_during_run'),f'Inputs changed: {relative}')
    if 'formal_receipt_sha256' in value:
        current(str(path.parent.relative_to(ROOT)/'formal-results.json'),value['formal_receipt_sha256'])
    if 'maude_probes_sha256' in value:
        current(str(path.parent.relative_to(ROOT)/'maude-probes.json'),value['maude_probes_sha256'])
    return value


def check():
    INPUTS.clear()
    main=read(EVIDENCE+'results.json')
    formal=read(EVIDENCE+'formal-results.json')
    require(formal['status']=='passed','Formal verification failed')
    proofs=formal['proofs']
    require(not proofs['custom_axioms'] and not proofs['native_proof_shortcuts'],'Unexpected proof dependencies')
    # An unchanged copied receipt must cover precisely these declarations.
    sys.path.insert(0,str(ROOT))
    import importlib.util
    spec=importlib.util.spec_from_file_location('core_verification',ROOT/'verify.py')
    core=importlib.util.module_from_spec(spec);spec.loader.exec_module(core)
    require(set(proofs['theorems'])==set(core.theorem_names()),'Incomplete theorem audit')
    scale=read('checks/evidence/scale-closure/results.json')
    scale_proofs=scale['formal']['theorems']
    require(len(scale_proofs)==17 and all(proofs['theorems'].get(n)==a for n,a in scale_proofs.items()),
            'Composed continuation proof audit differs')
    active_proofs=scale['formal']['active_theorems']
    require(len(active_proofs)==18 and all(proofs['theorems'].get(n)==a for n,a in active_proofs.items()),
            'Active owned-return proof audit differs')
    formation_proofs=scale['formal']['formation_theorems']
    require(len(formation_proofs)==14 and all(proofs['theorems'].get(n)==a for n,a in formation_proofs.items()),
            'Formation proof audit differs')
    active=scale['active_returns']
    require(active['passed'] and all(active['checks'].values()),'Active return execution failed')
    formation=active['formation']
    require((formation['pair_contacts'],formation['whole_contacts'],formation['folded_driver_calls'])==(12,18,1)
            and formation['detailed_equals_folded'],'Active composite return differs')
    require(formation['passed'] and all(formation['checks'].values()) and
            formation['detailed']['initial_composites']==0 and
            [r['after_contacts'] for r in formation['detailed']['formations']]==[24,60] and
            [r['observed_return_contacts'] for r in formation['detailed']['formations']]==[12,18],
            'Composites were not discovered from the unmarked shared fabric')
    require(formation['detailed']['formation_calls']==60 and formation['folded']['formation_calls']==38 and
            formation['detailed']['total_calls']==78 and formation['folded']['total_calls']==39,
            'Formation execution comparison differs')
    require(not formation['scope']['manually_assigned_composites'] and
            formation['scope']['two_matching_closed_returns_are_explicit_rule'] and
            formation['scope']['confirmation_holds_outward_continuation'],
            'Formation assumptions differ from the manuscript')
    require([r['first_return_contacts'] for r in active['prepared_phases']]==[24,23,22]
            and all(r['next_return_contacts']==24 and r['repeatable_boundary']
                    for r in active['prepared_phases']),'Partial-child continuation differs')
    for case,expected in zip(active['clock_experiments'],
                            ([('A',8,48),('B',8,32)],[('A',8,48),('B',8,32),('D',8,48)])):
        require(case['detailed_equals_folded'] and case['detailed']['clocks']['completed'] and
                [(r['period'],r['own_returns'],r['contacts'])
                 for r in case['detailed']['clocks']['readings']]==expected,'Active causal readout differs')
    require(active['scope']['initially_supplied_oriented_relations'] and
            active['scope']['initial_ownership_supplied'] and not active['scope']['derived_attraction'] and
            not active['scope']['derived_energy_mass'],'Active return scope differs')
    require(scale['scope']['same_recursive_handover'] and
            not scale['scope']['spontaneous_choice_of_initial_relations'] and
            not scale['scope']['emergent_three_dimensional_geometry'] and
            not scale['scope']['gravity_or_mass_energy_derived'],
            'Composed continuation scope differs')
    for case,expected in (('pair',[('A',8,360),('B',8,400)]),
                          ('three_interacting_periods',[('A',8,832),('B',8,1040),('D',8,832)])):
        result=scale[case]
        require(result['clocks']['completed'] and result['participants_conserved'] and
                [(r['period'],r['own_returns'],r['contacts']) for r in result['clocks']['readings']]==expected,
                'Composed continuation clock comparison differs: '+case)
        require(result['independent_pairs_checked']>0,'Missing independent event checks: '+case)
    for relative in ('scale-closure.md','verify_scale_closure.py'):
        INPUTS[relative]=digest(ROOT/relative)
    for name in ('returns','geometry','coupled','bridges','physics','contact-gravity'):
        comparison=read(f'checks/evidence/{name}/results.json')
        if name!='physics':read(f'checks/evidence/{name}/formal-results.json')
        else:
            external=comparison['external_verification']
            source_map(external['source_manifest_before_imports'])
            source_map(external['source_manifest_after_execution'])
            current('verify_physics.py',external['wrapper_sha256'])
    satbase=ROOT/'experiments/sat-continuations'
    sat=read('experiments/sat-continuations/evidence/verification.json',satbase)
    circuits=read('experiments/sat-continuations/evidence/circuit-verification.json',satbase)
    pressures=[]
    for separation,expected in ((2,17191),(4,4382),(6,1892)):
        report=read(EVIDENCE+f'pressure-R{separation}-65536.json')
        p=report['impulse_change_by_source']['B']
        require(Fraction(p[0]-p[1],2)==expected,f'Manuscript pressure R={separation}')
        require(report['participants_conserved'],'Pressure lost participants')
        pressures.append(expected)
    closed=read(EVIDENCE+'closed-pressure.json')
    current('checks/measure_closed_pressure.py',closed['observer_source_sha256'])
    require(all(c['source_closed'] and c['participants_conserved'] for c in closed['cases']),
            'Unclosed source excursion')
    summary=read(EVIDENCE+'pressure-summary.json')
    for item in summary['inputs']:current(item['path'],item['sha256'])
    current('checks/analyze_return_pressure.py',summary['analysis_source_sha256'])
    for suffix in ('','-quarter','-opposite'):
        report=read(EVIDENCE+f'moving-work{suffix}.json')
        require(report['result']['pair_distances']['A:B']==4,'Manuscript free-body separation')
        require(all(report['result']['return_work']['work_by_body'][b]=='19/1024' for b in ('A','B')),
                'Manuscript free-body work')
    observers=read(EVIDENCE+'observer-comparison.json')
    current('checks/compare_period_observers.py',observers['observer_source_sha256'])
    require(observers['causal_ranges_overlap'],'Changed-observer intervals are disjoint')
    energy=read(EVIDENCE+'exchange-work.json')
    current('checks/measure_exchange_work.py',energy['observer_source_sha256'])
    require(energy['counterexample_reproduced'] and not energy['fixed_participant_to_mechanical_work_conversion'],
            'Missing energetic counterexample')
    for n,row in enumerate(energy['cases'],1):
        require(row['closed_participants_spent']==2*n and
                Fraction(row['counted_body_work'])==Fraction(3*n*n,128),
                'Manuscript source-work comparison')
    pair=main['pair_phases'][0]['clocks']['readings']
    require(all(r['own_returns']==59 and r['reference_interval_bounds']==[63,66] for r in pair),
            'Manuscript pair clock comparison')
    require(all(r['own_returns']==48 for r in main['triple']['clocks']['readings']),
            'Manuscript triple clock comparison')
    require([r['measured_displacement'] for r in main['inertia']]==[4,2,1],'Manuscript inertia comparison')
    collective=main['collective']['result']['collective_work']['A+B']
    require([collective[k] for k in ('retained_work','translation_work','internal_work')]==['5/8','1/8','1/2'],
            'Manuscript collective work decomposition')
    flux=main['geometry']
    require(flux['neighbor_difference_relative_error']<.001365 and
            flux['inverse_distance_observation']['relative_residual']<.001891,'Manuscript flux discrepancy')
    energetic=read('checks/evidence/energy-returns/results.json')
    read('checks/evidence/energy-returns/formal-results.json')
    resolution=read('checks/evidence/energy-returns/clock-resolution.json')
    require([c['whole_return_error'] for c in resolution['cases']]==['-5/13','0','0'],
            'Manuscript finite clock resolution differs')
    bridge=read('checks/evidence/energy-returns/spatial-bridge.json')
    require(bridge['scope']['rectangle_from_conserved_links_and_complete_returns'] and
            bridge['scope']['spatial_mass_identity'] and
            not bridge['scope']['rectangle_from_four_contact_labels_alone'] and
            not bridge['scope']['gravity_binding_energy_implemented'],
            'Microscopic/spatial scope differs from the manuscript')
    require((bridge['microscopic']['handover_count'],bridge['microscopic']['rows'],
             bridge['microscopic']['returned_owners'],bridge['microscopic']['outward'])==(144,8,18,4),
            'Manuscript microscopic handovers differ')
    require([(r['impulse'],r['required_relativistic_energy'],r['consumed_field_participants'],r['required_price'])
             for r in bridge['gravity_compatibility']['cases']]==[(5,2,10,'1/5'),(9,6,18,'1/3')],
            'Manuscript 3D energetic compatibility differs')
    require(all(r['cutoff_clear'] and r['clocks']['completed'] for r in bridge['gravity_compatibility']['cases']),
            'Incomplete or clipped energetic compatibility control')
    require(energetic['scope']['conditional_mass_energy_theorem'] and
            not energetic['scope']['derived_from_four_contacts_alone'] and
            not energetic['scope']['full_three_dimensional_gravity_energy'],
            'Energetic construction scope differs from the manuscript')
    for case,expected_before,expected_after,clock in (
        ('pair',[56,2,0,58],[52,2,4,58],'12/13'),
        ('three_interacting_periods',[64,4,0,68],[56,6,6,68],'4/5')):
        row=energetic[case]
        fields=('retention','movement','radiation','total')
        require([row['energy_ledger']['before'][key] for key in fields]==expected_before and
                [row['energy_ledger']['after'][key] for key in fields]==expected_after,
                'Manuscript energy ledger differs: '+case)
        require(next(c for c in row['clocks'] if c['period']=='A')['radar_return_ratio']==clock,
                'Manuscript causal clock differs: '+case)
        require(all(e['executed_work_matches_transfer'] for e in row['exchanges']),
                'Energy work lacks actual completed return words')
    require([e['counted_work'] for e in energetic['recoil_series']['encounters']]==['2','4','-6'],
            'Manuscript braking balance differs')
    for row in energetic['mass_response']:
        require(Fraction(row['inertial_response'])==row['rest_energy']+1 and
                Fraction(row['work_inertia'])==row['rest_energy']+Fraction(1,2),
                'Manuscript inertial response differs')
    INPUTS['energy-returns.md']=digest(ROOT/'energy-returns.md')
    INPUTS['microscopic-energy.md']=digest(ROOT/'microscopic-energy.md')
    for name in ('verify.py','build.py','verify_bundle.py','render_results.py','style.css','manuscript.md',
                 'claims.md','reproduction.md','references.bib'):
        path=OUT/name
        if path.exists():INPUTS[str(path.relative_to(ROOT))]=digest(path)
    return dict(status='passed',checked_utc=datetime.now(timezone.utc).isoformat(),
        scope='Source and receipt audit; recorded checks are not rerun by this script',
        executor_conditions=len(main['checks']),lean_declarations=len(proofs['theorems']),
        energy_conditions=len(energetic['checks']),conditional_mass_energy_theorem=True,
        scale_closure_conditions=len(scale['checks']),scale_closure_declarations=len(scale_proofs),
        active_return_conditions=len(active['checks']),active_return_declarations=len(active_proofs),
        formation_conditions=len(formation['checks']),formation_declarations=len(formation_proofs),
        scale_closure_physical_laws_derived=False,
        microscopic_spatial_conditions=len(bridge['checks']),
        microscopic_product_derivation_requires_complete_owner_words=True,
        spatial_mass_identity=True,gravity_binding_energy_implemented=False,
        comparative_models=6,sat_stages=len(sat['stages']),circuit_stages=len(circuits['stages']),
        manuscript_facts=dict(pair_own_returns=59,pair_reference_bounds=[63,66],triple_own_returns=48,
            distant_impulses=pressures,collective_work=['5/8','1/8','1/2']),
        independent_subject_review=False,global_physical_energy_proved=False,
        sources_and_receipts=dict(sorted(INPUTS.items())))


def main():
    destination=OUT/'verification.json'
    try:result=check()
    except Exception:
        destination.unlink(missing_ok=True)
        raise
    destination.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n')
    print('PASS:',result['executor_conditions'],'executor conditions;',result['lean_declarations'],
          'Lean declarations;',len(INPUTS),'current source/receipt hashes')


if __name__=='__main__':main()
