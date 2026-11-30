"""Radar round trip of the executor's own clock protocol in different lattice directions at nearly equal
isotropic-metric distance r=|x|/2 (the metric the project's long-wave operator defines)."""
import sys,json,math
sys.dont_write_bytecode=True
from physics.return_geometry import contact_return_orbit
from physics.return_particles import DirectReturnParticles, run
def echo(addr,radius=26,window=8):
    g=contact_return_orbit(radius)
    places={'C':g.locate((0,0,0,0)),'A':g.locate(addr)}
    w=DirectReturnParticles(g,places,reference_returns=window,field=False,motion=False,cores={'A':1,'C':1})
    rep=run(w,event_budget=60_000_000)
    r=next(x for x in rep['clocks']['readings'] if x['period']=='A')
    lo,hi=r['reference_interval_bounds']
    return dict(addr=addr,R=sum(c for c in addr if c>0),r=round(math.sqrt(sum(c*c for c in addr))/2,3),bounds=[lo,hi],round_trip_C_returns=(hi-lo)/2,path_len=len(r['begin']['path'])-1,done=rep['clocks']['completed'])
for addr in ((14,-14,0,0),(10,10,-10,-10),(12,-4,-4,-4)):
    d=echo(addr); d['speed_r_per_RTT']=round(2*d['r']/d['round_trip_C_returns'],3) if d['round_trip_C_returns'] else None
    print(json.dumps(d),flush=True)
