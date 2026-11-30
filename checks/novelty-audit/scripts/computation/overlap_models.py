#!/usr/bin/env python3
"""Enumerate all models of the flagship overlap family by an independent argument and CaDiCaL blocking-clause loop."""
import os,subprocess,sys,tempfile
from itertools import combinations
from pathlib import Path
CAD=os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/cadical")
def read(path):
    cl=[];cur=[];n=0
    for l in Path(path).read_text().splitlines():
        if not l or l[0] in 'c':continue
        if l[0]=='p':n=int(l.split()[2]);continue
        for t in l.split():
            x=int(t)
            if x==0:cl.append(cur);cur=[]
            else:cur.append(x)
    return n,cl
for name,n0 in (("overlap-30-s4",30),("overlap-80-s4",80)):
    n,cl=read(f"cnf/{name}.cnf")
    models=[]
    while True:
        with tempfile.NamedTemporaryFile("w",suffix=".cnf",delete=False,dir=".") as f:
            f.write(f"p cnf {n} {len(cl)}\n");f.write("".join(" ".join(map(str,c))+" 0\n" for c in cl));p=f.name
        r=subprocess.run([CAD,"-q",p],capture_output=True,text=True);os.unlink(p)
        if r.returncode!=10:break
        m=[int(t) for l in r.stdout.splitlines() if l.startswith("v") for t in l.split()[1:] if t!="0"]
        models.append(m);cl.append([-x for x in m])
        if len(models)>200:break
    shared=4;I=range(n0-shared+1,n0+1)
    print(name,"variables",n,"models",len(models),"I-patterns",sorted(tuple(int(x>0) for x in m if abs(x) in I) for m in models),"L all true",all(all(x>0 for x in m if abs(x)<=n0-shared) for m in models),"R all false",all(all(x<0 for x in m if abs(x)>n0) for m in models))
