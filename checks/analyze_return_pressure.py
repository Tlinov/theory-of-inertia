"""Compare delivered impulse, counted holds and fully closed mediator returns."""
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'checks/evidence/periodic-executor'


def read(name):
    path=OUT/name
    report=json.loads(path.read_text())
    for name,digest in report['source_sha256'].items():
        if sha256((ROOT/name).read_bytes()).hexdigest()!=digest:
            raise RuntimeError(f'Stale executor source: {name}')
    for name,digest in report.get('observer_sources',{}).items():
        if sha256((ROOT/name).read_bytes()).hexdigest()!=digest:
            raise RuntimeError(f'Stale observer source: {name}')
    return report,dict(path=str(path.relative_to(ROOT)),sha256=sha256(path.read_bytes()).hexdigest())


def main():
    rows=[]
    inputs=[]
    for distance in (2,4,6):
        report,source=read(f'pressure-R{distance}-65536.json');inputs.append(source)
        begin,end=report['received_begin'],report['received_end']
        impulse=report['impulse_change_by_source']['B']
        inward=Fraction(impulse[0]-impulse[1],2)
        force=Fraction(report['inward_B_per_source_emission'])
        counts={name:end['accepted_boundary_count_by_source'].get(name,0)-begin['accepted_boundary_count_by_source'].get(name,0)
            for name in end['accepted_boundary_count_by_source'].keys()|begin['accepted_boundary_count_by_source'].keys()}
        extra=Fraction(end['contacts']-begin['contacts'],8)-8*report['own_returns']
        rows.append(dict(separation=distance,received_encounters=counts,inward_B_impulse=str(inward),
            own_returns=report['own_returns'],reference_returns=report['reference_returns'],
            reference_interval_bounds=report['causal_interval_bounds'],
            source_emissions=report['received_source_emission_count'],
            inward_per_C_return=str(inward/report['reference_returns']),inward_per_source_emission=str(force),
            scaled_by_separation_squared=str(distance*distance*force),
            counted_extra_internal_contacts_per_child=str(extra),twice_accepted_encounters=2*sum(counts.values()),
            endpoint_internal_residue=str(extra-2*sum(counts.values())),
            closed_stock_at_end=end['closed_pair_participants'],identities_conserved=report['participants_conserved']))
    closed,source=read('closed-pressure.json');inputs.append(source)
    for row in rows:
        control=next(c for c in closed['cases'] if c['cut_radius']==8 and c['separation']==row['separation'])
        predicted=Fraction(control['inward_per_returned_participant'])
        observed=Fraction(row['inward_per_source_emission'])
        row['closed_return_pressure_at_same_cut']=str(predicted)
        row['relative_difference_from_closed_excursions']=float(observed/predicted-1)
    result=dict(cases=rows,closed_return_controls=closed['cases'],inputs=inputs,
        analysis_source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
        scope='Received source-labelled pressure and complete-return controls; C/source normalizations kept separate; endpoint phases retained')
    (OUT/'pressure-summary.json').write_text(json.dumps(result,indent=2)+'\n')
    for row in rows:print(row)


if __name__=='__main__':main()
