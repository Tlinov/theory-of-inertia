"""Variational identities for a branched ensemble, checked independently."""

import sympy as s


def verify():
    g,L,c=s.symbols("g L c",positive=True)
    E=s.symbols("E0:4",positive=True)
    P=s.symbols("P0:4",real=True)
    w=s.symbols("w0:4",positive=True)
    pairs=((0,1),(1,2),(1,3),(0,3))
    B=s.zeros(4,4)
    for e,(i,j) in enumerate(pairs): B[i,e],B[j,e]=-1,1
    eps=[s.sqrt(E[i]**2+c*c*P[i]**2) for i in range(4)]
    H=sum(eps)-g*sum(w[e]*eps[i]*eps[j] for e,(i,j) in enumerate(pairs))
    N=[1-g*sum(w[e]*eps[j if i==k else i] for e,(i,j) in enumerate(pairs) if k in (i,j)) for k in range(4)]
    checks={}
    for i in range(4):
        checks[f"period_{i}_clock"]=s.simplify(s.diff(H,E[i])-N[i]*E[i]/eps[i])==0
        checks[f"period_{i}_velocity"]=s.simplify(s.diff(H,P[i])-N[i]*c*c*P[i]/eps[i])==0
    Fedge=s.Matrix([-g*w[e]*eps[i]*eps[j]/L for e,(i,j) in enumerate(pairs)])
    checks["total_momentum_conserved"]=sum(B*Fedge)==0
    # A small displacement of center k changes r_e by B[k,e] times it.
    # The clock-gradient identity is evaluated in the declared rest sector.
    rest={p:0 for p in P}
    force=(B*Fedge).subs(rest)
    for k in range(4):
        grad=sum(s.diff(N[k],w[e])*(-w[e]*B[k,e]/L) for e in range(4)).subs(rest)
        acc=N[k].subs(rest)*c*c*force[k]/E[k]
        checks[f"period_{k}_clock_gradient_acceleration"]=s.simplify(acc+N[k].subs(rest)*c*c*grad)==0
    v=s.Matrix(s.symbols("v0:4"))
    cycle=s.Matrix([-1,0,-1,1])
    checks["cycle_closure_preserved"]=(cycle.T*B.T*v)[0]==0
    A=s.symbols("a0:4",real=True)
    e=s.symbols("epsilon0:4",positive=True)
    energy=sum(e)-g*sum(w[k]*e[i]*e[j] for k,(i,j) in enumerate(pairs))
    Ni=[1-g*sum(w[k]*e[j if i==l else i] for k,(i,j) in enumerate(pairs) if l in (i,j)) for l in range(4)]
    checks["positive_sector_energy_identity"]=s.expand(energy-sum((1+Ni[k])*e[k]/2 for k in range(4)))==0
    if not all(checks.values()): raise AssertionError(checks)
    return checks
