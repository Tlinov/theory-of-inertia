"""Read the work of delayed boundary arrivals while both bodies can move."""
import argparse
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path

import measure_source_pressure as pressure
from physics.return_geometry import contact_return_orbit
from physics.return_particles import run
from physics.run_contact_gravity import manifest


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--window',type=int,default=1024)
    parser.add_argument('--children',type=int,default=512)
    parser.add_argument('--phase',type=int,choices=(0,2,4),default=0)
    parser.add_argument('--output',type=Path,default=pressure.control.ROOT/'checks/evidence/periodic-executor/moving-work.json')
    args=parser.parse_args()
    before=manifest()
    paths=[Path(__file__),Path(pressure.__file__),Path(pressure.control.__file__)]
    observers={str(p.relative_to(pressure.control.ROOT)):sha256(p.read_bytes()).hexdigest() for p in paths}
    graph=contact_return_orbit(8)
    placements={name:graph.locate(x) for name,x in
                {'A':(-3,3,0,0),'B':(3,-3,0,0),'C':(0,0,-7,7)}.items()}
    world=pressure.SourceObserved(graph,placements,reference_returns=args.window,
        cores={name:args.children for name in placements},field_carriers=1024,observe_work=True,
        phases={'B':args.phase})
    report=run(world,event_budget=len(graph.addresses)*(args.window+32)*32)
    if not report['clocks']['completed']:raise RuntimeError('C has not received both replies')
    changes=[r for r in report['return_work']['rows'] if any(r['received_impulse'])]
    first={name:next((r for r in report['movements'] if r['body']==name),None) for name in ('A','B')}
    checks=dict(
        accepted_delayed_encounters=bool(changes),
        both_bodies_transfer=all(first.values()),
        first_pair_transfers_reduce_separation=all(first.values()) and
            graph.separation(first['A']['after'],first['B']['after'])<6,
        all_counted_work_comparisons_exact=report['return_work']['every_closed_comparison_agrees'],
        impulse_acceleration=all([args.children*(Fraction(b)-Fraction(a)) for a,b in
            zip(r['velocity_before'],r['velocity_after'])]==r['received_impulse'] for r in changes),
        all_participants_conserved=report['participants_conserved'] and report['positive_participation_balance']['identities_conserved'])
    if before!=manifest() or observers!={str(p.relative_to(pressure.control.ROOT)):sha256(p.read_bytes()).hexdigest() for p in paths}:
        raise RuntimeError('Executor or observer sources changed during comparison')
    result=dict(children=args.children,phase_cut=args.phase,initial_separation=6,reference_returns=args.window,
        checks=checks,admissions=changes,result=report,source_sha256=before,observer_sources=observers,
        scope='Free bodies, initially empty response; work from their actual two half returns; readings carried to C')
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(checks,report['pair_distances'],report['return_work']['work_by_body'],flush=True)
    return 0 if all(checks.values()) else 1


if __name__=='__main__':raise SystemExit(main())
