#!/usr/bin/env python3
"""Sum-over-Cliffords baseline: classical Gauss-sum (Dickson/Dehaene-De Moor) elimination of all non-T variables,
then enumeration of the few T variables. Works on the project's saved 500-qubit input and grid."""
import sys,json,time
from pathlib import Path
EV=Path("/Users/amir/Desktop/Теория периодической инерции/experiments/quantum-continuations/evidence")
sys.path.insert(0,'.')
from q_strip import compile_terms,mul,rot
def gauss(spec):
    terms,nv,h,fixed=compile_terms(spec)
    # l[v] in Z8, adjacency A[v] for 4*x_u*x_v
    l={};A={};
    for s,k in terms.items():
        s=tuple(s)
        for v in s: l.setdefault(v,0);A.setdefault(v,0)
        if len(s)==1:l[s[0]]=(l[s[0]]+k)%8
        elif len(s)==2:
            a,b=s;l[a]=(l[a]+k)%8;l[b]=(l[b]+k)%8
            c=(-2*k)%8
            assert c%4==0
            if c==4:A[a]^=1<<b;A[b]^=1<<a
        else:raise ValueError("non-quadratic parity term")
    active=[v for v in range(nv) if v not in fixed]
    for v in active:l.setdefault(v,0);A.setdefault(v,0)
    tvars=[v for v in active if l[v]%4]
    assert all(l[v]%4 in (0,) for v in active if v not in tvars)
    b={v:(l[v]==4) for v in active if v not in tvars}
    tset=set(tvars);tmask=sum(1<<v for v in tvars)
    alive=set(active)-tset;sign=0;twos=0;cons=[];ops=0
    def bits(m):
        while m:
            lsb=m&-m;yield lsb.bit_length()-1;m^=lsb
    while alive:
        u=min(alive,key=lambda x:(A[x]&~tmask).bit_count())
        nb=A[u];free=nb&~tmask
        if free==0:
            # constraint f(x_T)=b_u, or factor 2/zero
            f=nb&tmask
            if f==0:
                if b[u]:return ("zero",ops)
            else:cons.append((f,int(b[u])))
            for w in bits(nb):A[w]^=1<<u
            A[u]=0;alive.discard(u);twos+=1;continue
        v=(free&-free).bit_length()-1
        fu=A[u]^(1<<v);gv=A[v]^(1<<u);f0,g0=int(b[u]),int(b[v])
        bu=(1<<u)|(1<<v)
        for w in bits(fu|gv):A[w]&=~bu
        A[u]=A[v]=0;alive.discard(u);alive.discard(v);twos+=1
        # add (f+f0)(g+g0)
        if f0&g0:sign^=1
        touched=fu|gv
        for w in bits(touched):
            inf=(fu>>w)&1;ing=(gv>>w)&1
            if inf:A[w]^=gv
            if ing:A[w]^=fu
            A[w]&=~(1<<w)
            ops+=1
            if w in tset:
                # linear parts on T vars accumulate in l mod 8 (4 per unit)
                if (inf&ing)^(f0&ing)^(g0&inf):l[w]=(l[w]+4)%8
            else:
                if (inf&ing)^(f0&ing)^(g0&inf):b[w]=not b[w]
    # enumerate T vars
    idx={v:i for i,v in enumerate(tvars)}
    total=(0,0,0,0)
    for x in range(1<<len(tvars)):
        val=sum(1<<v for v in tvars if x>>idx[v]&1)
        if any(((val&f).bit_count()&1)!=r for f,r in cons):continue
        ph=0
        for v in tvars:
            if x>>idx[v]&1:
                ph+=l[v]
                ph+=4*((A[v]&val).bit_count())  # counted twice => handle below
        # each edge counted twice (4+4=0): recompute quadratic explicitly
        ph=sum(l[v] for v in tvars if x>>idx[v]&1)
        q=0
        for i,v in enumerate(tvars):
            if x>>i&1:
                for w in tvars[i+1:]:
                    if (x>>idx[w]&1) and (A[v]>>w)&1:q^=1
        ph=(ph+4*q+4*sign)%8
        total=tuple(p+q2 for p,q2 in zip(total,rot((1,0,0,0),ph)))
    return ("value",total,twos,h,len(tvars),ops)
if __name__=="__main__":
    spec=json.loads((EV/"sparse-wide-500-input.json").read_text())
    t=time.perf_counter()
    r=gauss(spec);dt=time.perf_counter()-t
    res=json.loads((EV/"sparse-wide-500-result.json").read_text())["amplitude"]
    tot,tw,h,nt,ops=r[1:]
    # normalise: amplitude = total * 2^tw / sqrt2^h
    g=0
    for x in tot:g|=x
    tz=(g&-g).bit_length()-1 if g else 0
    tot=tuple(x>>tz for x in tot);tw+=tz
    print("500-qubit wide: my coeff",tot,"sqrt2_power",2*tw-h,"t_vars",nt,"ops",ops,"seconds",round(dt,4))
    print(" project coeff",res["coefficients"],"sqrt2_power",res["sqrt2_power"],"project seconds",res["evaluation_seconds"])
