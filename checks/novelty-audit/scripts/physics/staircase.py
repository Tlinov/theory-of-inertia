import sys,json
sys.dont_write_bytecode=True
from physics.energy_period import EnergyPeriod, ReturnUnit
def stair(a,b,N=40):
    body=EnergyPeriod.make('A',a,b)
    rows=[];arrived=0
    for i in range(N):
        body.admit([ReturnUnit.make('src',i,1)])
        arrived+=1
        res=body.scatter(1)
        A,Bb=len(body.positive),len(body.negative)
        if res is not None and (res if not isinstance(res,tuple) else True):
            rows.append(dict(after_arrivals=arrived,state=(A,Bb)))
    return rows,(len(body.positive),len(body.negative))
for a,b in ((12,12),(13,13),(30,30),(110,110)):
    print((a,b),stair(a,b,N=min(40,2*a)))
