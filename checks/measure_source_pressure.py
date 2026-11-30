"""Resolve the actually delivered boundary impulse by emitting period.

The reference is an ordinary interacting body. Its contribution must be
distinguished from B's when interpreting a distant A/B comparison.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

import measure_return_scaling as control


class SourceObserved(control.ReturnParticles):
    def __init__(self,*args,**kwargs):
        super().__init__(*args,**kwargs)
        self.observed_impulses=Counter()
        self.observed_emissions=Counter()

    def _body_return(self,site,body,outgoing):
        before=len(self.field_free[body.name])
        super()._body_return(site,body,outgoing)
        self.observed_emissions[body.name]+=max(0,before-len(self.field_free[body.name]))

    def _encounter(self,site,body,signal,outgoing):
        accepted=signal.kind=='boundary' and bool(self.field_free[body.name])
        source,port=signal.source,signal.port
        super()._encounter(site,body,signal,outgoing)
        if accepted:self.observed_impulses[body.name,source,port]+=1

    def _arrive(self,site,previous,signal,outgoing):
        body=self._resident(site,signal.target)
        delivered=body is not None and not signal.back
        reading=delivered and signal.kind=='read'
        super()._arrive(site,previous,signal,outgoing)
        if reading:
            contributions={}
            for (target,emitter,(give,receive)),amount in self.observed_impulses.items():
                if target==body.name:
                    charge=contributions.setdefault(emitter,[0]*4)
                    charge[give]-=amount
                    charge[receive]+=amount
            signal.payload['received_impulse_by_source']=contributions
            signal.payload['accepted_boundary_count_by_source']={source:sum(amount for (target,emitter,port),amount
                in self.observed_impulses.items() if target==body.name and emitter==source)
                for source in contributions}
            signal.payload['owned_emissions']=self.observed_emissions[body.name]


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--separation',type=int,default=6)
    parser.add_argument('--window',type=int,default=1024)
    parser.add_argument('--radius',type=int,default=8)
    parser.add_argument('--carriers',type=int,default=128)
    parser.add_argument('--prepare',type=int,default=0)
    parser.add_argument('--output',type=Path,default=control.ROOT/'checks/evidence/periodic-executor/source-pressure.json')
    args=parser.parse_args()
    paths=[Path(__file__),Path(control.__file__)]
    before={str(p.relative_to(control.ROOT)):sha256(p.read_bytes()).hexdigest() for p in paths}
    executor=control.manifest()
    control.ReturnParticles=SourceObserved
    result=control.measure(args.separation,args.window,args.radius,carriers=args.carriers,prepare=args.prepare)
    begin=result['received_begin']['received_impulse_by_source']
    end=result['received_end']['received_impulse_by_source']
    contributions={name:[b-a for a,b in zip(begin.get(name,[0]*4),end.get(name,[0]*4))]
                   for name in begin.keys()|end.keys()}
    result['impulse_change_by_source']=contributions
    emitted=result['source_end']['owned_emissions']-result['source_begin']['owned_emissions']
    result['received_source_emission_count']=emitted
    source=contributions.get('B',[0]*4)
    result['inward_B_per_source_emission']=str(control.Fraction(source[0]-source[1],2*emitted)) if emitted else None
    result['source_sha256']=executor
    result['observer_sources']=before
    if (executor!=control.manifest() or before!={str(p.relative_to(control.ROOT)):sha256(p.read_bytes()).hexdigest() for p in paths}):
        raise RuntimeError('Sources changed during the source-resolved comparison')
    output=args.output
    output.write_text(json.dumps(result,indent=2)+'\n')
    print('separation',args.separation,'received impulse by source',contributions,flush=True)


if __name__=='__main__':
    main()
