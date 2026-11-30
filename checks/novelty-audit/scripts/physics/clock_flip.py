"""Check: clocks and invariants in Direct executor do not know the sign of the force.
Pinned, R=2: compare every reported clock count and identities between normal and flipped rule."""
import sys,json
sys.dont_write_bytecode=True
from wep_sign import *
out={}
for cls in (DirectReturnParticles,Flipped):
    g,w=world(cls,4,8,8,8,2048,False)
    rep=run(w,event_budget=len(g.addresses)*(2048+32)*64)
    rd={r['period']:(r['own_returns'],tuple(r['reference_interval_bounds'])) for r in rep['clocks']['readings']}
    out[cls.__name__]=dict(clocks=rd,labels=rep['participants_conserved'],charge=rep['directed_exchange_charge'],
        bal=rep['positive_participation_balance']['total'],holds=rep['foreign_holds'],emit=rep['radiation_emitted'],
        A=charge(w.bodies['A']))
print(json.dumps(out,default=str,indent=0))
