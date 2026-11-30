"""A finite-window stationary pressure/clock comparison of the causal executor.

Only the observer adds the directional inventory to received clock readings.
Bodies are held at their contact address in this control; the main experiment
releases them. This file deliberately reports fits without asserting a law.
"""
from hashlib import sha256
from fractions import Fraction
import argparse
import json
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from physics.return_geometry import contact_return_orbit
from physics.return_particles import DirectReturnParticles as ReturnParticles,run
from physics.run_contact_gravity import manifest


def measure(separation,window=1024,radius=8,*,carriers=128,prepare=0):
    graph=contact_return_orbit(radius)
    half=separation//2
    placements={name:graph.locate(address) for name,address in
      {'A':(-half,half,0,0),'B':(half,-half,0,0),'C':(0,0,1-radius,radius-1)}.items()}
    world=ReturnParticles(graph,placements,reference_returns=window,motion=False,cores={name:8 for name in placements},
                          field_carriers=carriers,prepare_returns=prepare)
    original=world._arrive
    def observe(site,previous,signal,outgoing):
        read=signal.kind=='read' and world._resident(site,signal.target) is not None and not signal.back
        original(site,previous,signal,outgoing)
        if read:
            charge=[0]*4
            for credit in world.bodies[signal.target].open_steps:
                give,receive=credit.port
                charge[give]-=1
                charge[receive]+=1
            signal.payload['open_charge']=charge
            body=world.bodies[signal.target]
            signal.payload['closed_pair_participants']=2*len(world.field_free[signal.target])
            signal.payload['directed_participants']=len(body.open_steps)
            signal.payload['quadratic_motion_candidate']=str(Fraction(sum(p*p for p in charge),4*len(body.cores)))
    world._arrive=observe
    report=run(world,event_budget=len(graph.addresses)*(window+prepare+32)*32)
    if not report['clocks']['completed']:
        raise RuntimeError('The causal comparison did not complete')
    a=next(r for r in report['clocks']['readings'] if r['period']=='A')
    b=next(r for r in report['clocks']['readings'] if r['period']=='B')
    change=[b-a for a,b in zip(a['begin']['open_charge'],a['end']['open_charge'])]
    return dict(separation=separation,reference_returns=window,prepare_reference_returns=prepare,
                pair_reservoir_per_body=carriers,own_returns=a['own_returns'],
                causal_interval_bounds=a['reference_interval_bounds'],pressure_inventory_change=change,
                inward_pressure_per_reference_return=(change[0]-change[1])/(2*window),
                clock_count_ratio=a['own_returns']/window,participants_conserved=report['participants_conserved'],
                directed_exchange_charge=report['directed_exchange_charge'],
                positive_participation_balance=report['positive_participation_balance'],
                quadratic_motion_change=str(Fraction(a['end']['quadratic_motion_candidate'])-Fraction(a['begin']['quadratic_motion_candidate'])),
                closed_pair_participation_change=a['end']['closed_pair_participants']-a['begin']['closed_pair_participants'],
                received_begin=a['begin'],received_end=a['end'],source_begin=b['begin'],source_end=b['end'],
                events=report['executed_local_returns'])


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--window',type=int,default=1024)
    parser.add_argument('--radius',type=int,default=8)
    parser.add_argument('--carriers',type=int,default=128)
    parser.add_argument('--prepare',type=int,default=0)
    parser.add_argument('--output',type=Path,default=ROOT/'checks/evidence/periodic-executor/scaling-control.json')
    args=parser.parse_args()
    before=manifest()
    rows=[]
    for separation in (2,4,6):
        row=measure(separation,args.window,args.radius,carriers=args.carriers,prepare=args.prepare)
        rows.append(row)
        print(row,flush=True)
    if before!=manifest():raise RuntimeError('Sources changed during measurement')
    result=dict(cases=rows,source_sha256=before,
       observer_source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
       scope='Pinned-body finite-window causal control; no force fit is used by the executor')
    args.output.write_text(json.dumps(result,indent=2)+'\n')


if __name__=='__main__':main()
