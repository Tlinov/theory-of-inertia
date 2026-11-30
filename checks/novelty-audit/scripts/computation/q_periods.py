#!/usr/bin/env python3
"""Classical baselines for HIDDEN-PERIODS/CRYPTO-DEMO numbers, plus gate statistics from saved tapes (read-only)."""
import json,math,time,struct,glob,re
from pathlib import Path
Q=Path("/Users/amir/Desktop/Теория периодической инерции/experiments/quantum-continuations/evidence")
def trial(n,limit=10**6):
    for p in [2]+list(range(3,limit,2)):
        if n%p==0:return p
    return None
def pminus1(n,B=200):
    a=2
    for k in range(2,B):
        a=pow(a,k,n);g=math.gcd(a-1,n)
        if 1<g<n:return g,k
    return None,None
for N,a in ((21,5),(35,3),(77,5),(143,5),(221,3),(4369,3),(50218199741,3),(15750671605240657,3)):
    t=time.perf_counter();p=trial(N);d1=time.perf_counter()-t
    t=time.perf_counter();g,k=pminus1(N);d2=time.perf_counter()-t
    # multiplicative order by direct walk with Python ints
    t=time.perf_counter();r=1;x=a%N
    while x!=1:x=x*a%N;r+=1
    d3=time.perf_counter()-t
    print(f"N={N} bits={N.bit_length()} smallest_factor={p} trial_us={d1*1e6:.1f} pminus1_factor={g}@k={k} us={d2*1e6:.1f} order({a})={r} walk_us={d3*1e6:.1f}")
R=struct.Struct('<B3x4I')
def count(path):
    p=Path(path)
    with p.open('rb') as f:
        layout=json.loads(f.readline());data=f.read()
    c={}
    for rec in R.iter_unpack(data):c[rec[0]]=c.get(rec[0],0)+1
    return layout,c
names={1:'H',2:'X',3:'CX',4:'CCX',5:'CSWAP',6:'SWAP',7:'CP',8:'CPdg',9:'C3X',10:'T',11:'ID'}
for stem in ('sha-closed-64','sha-expanded-64','rsa-folded','rsa-expanded'):
    layout,c=count(Q/'crypto-demo'/f'{stem}.gates')
    tot=sum(layout[k] for k in ('phase','work','scratch','modulus','base'))
    print(stem,layout,'total_qubits',tot,{names.get(k,k):v for k,v in sorted(c.items())})
