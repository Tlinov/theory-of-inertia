#!/usr/bin/env python3
"""Aer MPS with an explicit nearest-neighbour layout (swap, gate, swap back), amplitude contracted from the returned MPS."""
import json,math,sys,time,signal
from pathlib import Path
import numpy as np
from qiskit import QuantumCircuit
from qiskit_aer import AerSimulator
EV=Path("/Users/amir/Desktop/Теория периодической инерции/experiments/quantum-continuations/evidence")
stem,th,chi=sys.argv[1],float(sys.argv[2]),int(sys.argv[3])
signal.alarm(int(sys.argv[4]) if len(sys.argv)>4 else 280)
spec=json.loads((EV/f"{stem}-input.json").read_text())
res=json.loads((EV/f"{stem}-result.json").read_text())["amplitude"]
t=time.perf_counter()
qc=QuantumCircuit(spec["qubits"])
def two(op,a,b):
    lo,hi=sorted((a,b))
    path=list(range(hi-1,lo,-1))   # move hi down next to lo
    for k in path:qc.swap(k,k+1)
    x,y=(lo,lo+1) if a<b else (lo+1,lo)
    getattr(qc,op)(x,y)
    for k in reversed(path):qc.swap(k,k+1)
for g in spec["gates"]:
    if g[0]=="t":
        for _ in range(g[2]):qc.t(g[1])
    elif g[0]=="h":qc.h(g[1])
    else:two(g[0],g[1],g[2])
qc.save_matrix_product_state(label="mps")
build=time.perf_counter()-t
be=AerSimulator(method="matrix_product_state",max_parallel_threads=1,matrix_product_state_truncation_threshold=th,matrix_product_state_max_bond_dimension=chi)
t=time.perf_counter();r=be.run(qc,shots=1,seed_simulator=19,optimization_level=0).result();run=time.perf_counter()-t
assert r.success,r
gammas,lams=r.data(0)["mps"]
t=time.perf_counter()
v=np.array([[1.0+0j]]);logs=0.0
for q,(G0,G1) in enumerate(gammas):
    v=v@np.asarray(G0)
    if q<len(lams):v=v*np.asarray(lams[q])
    s=np.abs(v).max();v=v/s;logs+=math.log2(s)
amp=complex(v[0,0]);mag=math.log2(abs(amp))+logs
contract=time.perf_counter()-t
zeta=complex(1,1)/math.sqrt(2)
c=[int(x) for x in res["coefficients"]];scale=max(abs(x) for x in c)
ex=sum((x/scale)*zeta**k for k,x in enumerate(c))
exact_log=math.log2(abs(ex))+math.log2(scale)+res["sqrt2_power"]/2
print(json.dumps(dict(stem=stem,th=th,chi=chi,build_s=round(build,3),aer_run_s=round(run,3),contract_s=round(contract,3),max_bond=max(len(l) for l in lams),
  log2_abs_amp=round(mag,6),exact=round(exact_log,6),log2_error=abs(mag-exact_log),phase_err=float(abs(np.angle(amp/ (ex/abs(ex))))))))
