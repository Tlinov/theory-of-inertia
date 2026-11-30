#!/usr/bin/env python3
"""Textbook variable elimination (min-degree, no Clifford rules) on the project's saved gate lists; exact Z[zeta_8]."""
import sys,json,time,heapq
from pathlib import Path
Q=Path("/Users/amir/Desktop/Теория периодической инерции/experiments/quantum-continuations/evidence")
def mul(a,b):
    a0,a1,a2,a3=a;b0,b1,b2,b3=b
    return (a0*b0-a1*b3-a2*b2-a3*b1, a0*b1+a1*b0-a2*b3-a3*b2, a0*b2+a1*b1+a2*b0-a3*b3, a0*b3+a1*b2+a2*b1+a3*b0)
def rot(a,k):
    k&=7
    if k>=4:a=(-a[0],-a[1],-a[2],-a[3]);k-=4
    for _ in range(k):a=(-a[3],a[0],a[1],a[2])
    return a
def compile_terms(spec):
    n=spec["qubits"];wires=[frozenset() for _ in range(n)];var=0;terms={};h=0
    def addterm(s,k):
        if not s:return
        k=(terms.get(s,0)+k)%8
        if k:terms[s]=k
        else:terms.pop(s,None)
    def product(a,b):
        addterm(a,2);addterm(b,2);addterm(a^b,6)
    for g in spec["gates"]:
        op=g[0]
        if op=="h":
            f=frozenset((var,));var+=1;h+=1;product(wires[g[1]],f);wires[g[1]]=f
        elif op=="t":addterm(wires[g[1]],g[2]%8)
        elif op=="cx":wires[g[2]]=wires[g[1]]^wires[g[2]]
        elif op=="cz":product(wires[g[1]],wires[g[2]])
        else:raise ValueError(op)
    fixed={next(iter(w)):False for w in wires if len(w)==1}
    assert all(len(w)==1 for w in wires)
    out={}
    for s,k in terms.items():
        r=frozenset(v for v in s if v not in fixed)
        if r:out[r]=(out.get(r,0)+k)%8
    return {s:k for s,k in out.items() if k},var,h,fixed
def eliminate(terms,nvars,fixed,max_width=26):
    # factors: list of (scope tuple, table dict/ list of amps) ; parity terms expanded lazily
    fac=[];inc={v:set() for v in range(nvars) if v not in fixed}
    for s,k in terms.items():
        fid=len(fac);fac.append((tuple(sorted(s)),k))
        for v in s:inc[v].add(fid)
    twos=0;scalar=(1,0,0,0)
    heap=[(len(inc[v]),v) for v in inc];heapq.heapify(heap);alive=set(inc)
    def neigh(v):
        s=set()
        for f in inc[v]:s.update(fac[f][0])
        s.discard(v);return s
    maxw=0;steps=0
    while alive:
        d,v=heapq.heappop(heap)
        if v not in alive:continue
        nb=neigh(v)
        if len(nb)!=d:
            heapq.heappush(heap,(len(nb),v));continue
        ids=list(inc[v]);bd=sorted(nb);w=len(bd);maxw=max(maxw,w)
        if w>max_width:raise RuntimeError("width")
        pos={u:i+1 for i,u in enumerate(bd)};pos[v]=0
        fs=[]
        for f in ids:
            sc,val=fac[f]
            idx=[pos[u] for u in sc]
            fs.append((idx,val))
        vals=[None]*(1<<w)
        for out in range(1<<w):
            total=(0,0,0,0)
            for b in (0,1):
                asg=(out<<1)|b;a=(1,0,0,0)
                for idx,val in fs:
                    if isinstance(val,int):
                        if sum((asg>>j)&1 for j in idx)&1:a=rot(a,val)
                    else:
                        ix=0
                        for i,j in enumerate(idx):ix|=((asg>>j)&1)<<i
                        a=mul(a,val[ix])
                total=tuple(x+y for x,y in zip(total,a))
            vals[out]=total
        # divide common powers of two (exact bookkeeping only)
        g=0
        for t in vals:
            for x in t:g|=x
        if g:
            tz=(g&-g).bit_length()-1
            if tz:
                vals=[tuple(x>>tz for x in t) for t in vals];twos+=tz
        for f in ids:
            for u in fac[f][0]:
                inc[u].discard(f)
        alive.discard(v);steps+=1
        if w==0:
            scalar=mul(scalar,vals[0])
            g=0
            for x in scalar:g|=x
            if g:
                tz=(g&-g).bit_length()-1
                if tz:scalar=tuple(x>>tz for x in scalar);twos+=tz
        else:
            fid=len(fac);fac.append((tuple(bd),vals))
            for u in bd:inc[u].add(fid)
        for u in bd:
            if u in alive:heapq.heappush(heap,(len(neigh(u)),u))
    return scalar,twos,maxw,steps
def run(path):
    spec=json.loads(Path(path).read_text())
    t0=time.perf_counter();terms,nv,h,fixed=compile_terms(spec);t1=time.perf_counter()
    sc,tw,maxw,steps=eliminate(terms,nv,fixed);t2=time.perf_counter()
    return dict(coeff=[str(x) for x in sc],sqrt2_power=2*tw-h,compile_s=round(t1-t0,3),elim_s=round(t2-t1,3),max_width=maxw,steps=steps)
if __name__=="__main__":
    sys.set_int_max_str_digits(100000)
    for stem in sys.argv[1:]:
        r=run(Q/f"{stem}-input.json")
        res=json.loads((Q/f"{stem}-result.json").read_text())["amplitude"]
        # compare up to the same Z[zeta] element: normalise by removing common factors of (2) and sqrt2 scaling
        print(stem,json.dumps({k:v for k,v in r.items() if k!='coeff'}),"equal_exact",r["coeff"]==res["coefficients"] and r["sqrt2_power"]==res["sqrt2_power"],"project_eval_s",round(res["evaluation_seconds"],4),flush=True)
        if r["coeff"]!=res["coefficients"]:
            print(" mine",r["coeff"][:2],r["sqrt2_power"]," project",res["coefficients"][:2],res["sqrt2_power"])
