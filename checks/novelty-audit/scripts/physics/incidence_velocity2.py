import sys,json,math
sys.dont_write_bytecode=True
from fractions import Fraction
from physics.incidence_experiment import calibration_graph
from physics.return_particles import ReturnParticles, run
def trial(n,prepare,window=32,length=6000):
    graph=calibration_graph(length=length)
    places={k:graph.locate(a) for k,a in {'A':(0,0,1,-1),'B':(-2,2,0,0),'C':(-4,4,2,-2)}.items()}
    world=ReturnParticles(graph,places,reference_returns=window,prepare_returns=prepare,
        cores={'A':1,'B':4,'C':1},field=False,folded=True,native=True,
        radial_rings={'A':('11','11'),'B':('11','11'),'C':('11','11')},
        field_carriers=max(128,2*n),
        impacts={'B':tuple(('A',(1,0)) for _ in range(n))})
    rep=run(world,event_budget=200_000_000)
    r=next(x for x in rep['clocks']['readings'] if x['period']=='A')
    dx=r['end']['site'][0]-r['begin']['site'][0]
    lo,hi=r['reference_interval_bounds']
    ret=r['end']['retention_reading']
    ret0=r['begin']['retention_reading']
    radar=(lo+hi)/2
    v=dx/radar
    # c=16 sites per C return (signal speed measured by the project's own echo calibration)
    beta=v/16
    nn=abs(ret0['momentum'][0])
    return dict(n=n,J_begin=ret0['momentum'][0],J_end=ret['momentum'][0],W=ret['energy_units'],L=ret['retained_incidence'],dx=dx,bounds=[lo,hi],
        v_sites_per_C=round(v,3),beta=round(beta,4),word_reading_D_over_W=round(nn/(4+nn),4),
        SR_with_same_slope=round((nn/16)/math.sqrt(1+(nn/16)**2),4),newton=round(nn/16,4),own=r['own_returns'],done=rep['clocks']['completed'],budget=rep['budget_exhausted'])
for n,prep in ((1,32),(2,48),(4,64),(6,96),(8,128),(10,160),(12,240),(14,400)):
    print(json.dumps(trial(n,prep)),flush=True)
