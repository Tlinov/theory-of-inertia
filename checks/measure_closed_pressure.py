"""Measure the neighbor imbalance of fully returned mediator excursions.

This control completes every source continuation. It isolates the finite cut
and residual port phase from the finite-window live-body pressure experiment.
The sampled target is a readout of neighbor visits, not a moving body.
"""
import argparse
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from physics.return_geometry import contact_return_orbit
from physics.period_fabric import PeriodFabric
from physics.run_contact_gravity import manifest


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--radii',type=int,nargs='+',default=[8,16,24])
    parser.add_argument('--participants',type=int,default=65536)
    parser.add_argument('--output',type=Path,default=ROOT/'checks/evidence/periodic-executor/closed-pressure.json')
    args=parser.parse_args()
    before=manifest()
    observer=sha256(Path(__file__).read_bytes()).hexdigest()
    rows=[]
    for radius in args.radii:
        graph=contact_return_orbit(radius)
        for separation in (2,4,6):
            half=separation//2
            target=graph.locate((-half,half,0,0))
            source=graph.locate((half,-half,0,0))
            result=PeriodFabric(graph).returned(args.participants,source=source)
            pressure=[0]*4
            for at in graph.neighbors[target]:
                a,b=graph.port(target,at)
                pressure[a]-=result['visits'][at]
                pressure[b]+=result['visits'][at]
            inward=Fraction(pressure[0]-pressure[1],2*args.participants)
            row=dict(cut_radius=radius,separation=separation,neighbor_inventory=pressure,
                inward_per_returned_participant=str(inward),scaled_by_separation_squared=str(separation**2*inward),
                source_participants=args.participants,source_closed=result['source_closed'],
                participants_conserved=result['participants_conserved'],literal_handoffs=result['literal_handoffs'],
                evaluated_handoffs=result['evaluated_handoffs'])
            rows.append(row)
            print(row,flush=True)
    if before!=manifest() or observer!=sha256(Path(__file__).read_bytes()).hexdigest():
        raise RuntimeError('Sources changed during closed return measurement')
    args.output.write_text(json.dumps(dict(cases=rows,source_sha256=before,
        observer_source_sha256=observer,scope=__doc__),indent=2)+'\n')


if __name__=='__main__':main()
