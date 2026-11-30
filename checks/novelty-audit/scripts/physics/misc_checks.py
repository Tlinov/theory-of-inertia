import sys,json
sys.dont_write_bytecode=True
from physics.return_weave import RadialWeave
from physics.period_body import OpenReturn
# (g) radial rings as one-shot binary overflow counter
def run_rings(rings,maxn=40):
    w=RadialWeave(tuple(rings)); out=[]
    for i in range(maxn):
        w.admit(OpenReturn((0,1),'x',('p',i)))
        emitted=0
        while w.reached is not None or w.waiting:
            ev=w.advance(); emitted+=len(ev.emitted)
        out.append(emitted)
    return out,tuple(w.rings)
for rings in (('11','00'),('11','11','00'),('00','00'),('11','00','00'),('11','11','11','00'),('00','11','00'),('11','11')):
    seq,final=run_rings(rings,12)
    bits=[1 if r=='00' else 0 for r in rings]
    value=sum(b<<i for i,b in enumerate(bits))
    print(rings,'value',value,'modulus',1<<len(bits),'overflow after',(1<<len(bits))-value,'release pattern',seq,'final',final)
