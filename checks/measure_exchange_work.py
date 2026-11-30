"""Test the proposed identification of fixed participant stock with work.

The source is an ordinary period: emitted partners give it the real recoil.
One and two emissions spend respectively one and two closed pairs, while
their completed center work is quadratic. No compensating potential is added.
"""
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from physics.return_geometry import contact_return_orbit
from physics.return_particles import DirectReturnParticles as ReturnParticles,run
from physics.run_contact_gravity import manifest


def main():
    before=manifest();observer=sha256(Path(__file__).read_bytes()).hexdigest()
    graph=contact_return_orbit(8)
    positions={name:graph.locate(x) for name,x in
               {'A':(0,0,0,0),'B':(0,-2,2,0),'C':(0,0,-7,7)}.items()}
    rows=[]
    for amount in (1,2,3,4):
        world=ReturnParticles(graph,positions,reference_returns=24,cores={'A':32,'B':64,'C':8},
            field=False,impacts={'B':[('A',(1,0))]*amount},observe_work=True)
        report=run(world)
        closed=2*sum(len(pool) for pool in world.field_free.values())
        work=sum((Fraction(value) for value in report['return_work']['work_by_body'].values()),Fraction())
        rows.append(dict(source_pairs=amount,closed_participants_spent=768-closed,
            counted_body_work=str(work),work_per_spent_participant=str(work/(768-closed)),
            source_recoil_work=report['return_work']['work_by_body']['B'],
            recipients_work=report['return_work']['work_by_body']['A'],
            participants_conserved=report['participants_conserved'],
            causal_clock_protocol=report['clocks'],
            positive_participation_balance=report['positive_participation_balance']))
    fixed_conversion=len({row['work_per_spent_participant'] for row in rows})==1
    if before!=manifest() or observer!=sha256(Path(__file__).read_bytes()).hexdigest():
        raise RuntimeError('Sources changed during exchange-work measurement')
    result=dict(cases=rows,source_sha256=before,observer_source_sha256=observer,
        fixed_participant_to_mechanical_work_conversion=fixed_conversion,
        scope=__doc__,counterexample_reproduced=not fixed_conversion and
            all(row['participants_conserved'] for row in rows))
    (ROOT/'checks/evidence/periodic-executor/exchange-work.json').write_text(json.dumps(result,indent=2)+'\n')
    print([(row['source_pairs'],row['counted_body_work'],row['work_per_spent_participant']) for row in rows])
    print('fixed conversion',fixed_conversion)


if __name__=='__main__':main()
