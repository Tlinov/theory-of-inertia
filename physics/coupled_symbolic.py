"""Verify the shared Hamiltonian and owner energy-current identities."""
import sympy as s


def verify():
    g,k=s.symbols('g k',positive=True)
    q=s.symbols('q0:2',real=True)
    p=s.symbols('p0:2',real=True)
    u=s.symbols('u0:2',real=True)
    v=s.symbols('v0:2',real=True)
    N=[s.exp(-g*x) for x in u]
    h=[p[i]**2/2+1-s.cos(q[i])+(q[0]-q[1])**2/4 for i in range(2)]
    densities=[N[i]*h[i]+v[i]**2/2+k*(u[0]-u[1])**2/4 for i in range(2)]
    H=sum(densities)
    check={}
    for i in range(2):
        check[f'clock_{i}']=s.simplify(s.diff(H,p[i])-N[i]*p[i])==0
        check[f'energy_source_{i}']=s.simplify(-s.diff(H,u[i])-(g*N[i]*h[i]-k*(u[i]-u[1-i])))==0
        check[f'phase_force_{i}']=s.simplify(-s.diff(H,q[i])+N[i]*s.sin(q[i])+(N[0]+N[1])*(q[i]-q[1-i])/2)==0
    current=(q[0]-q[1])*N[0]*N[1]*(p[0]+p[1])/2+k*(u[0]-u[1])*(v[0]+v[1])/2
    derivative=sum(s.diff(densities[0],q[i])*s.diff(H,p[i])-s.diff(densities[0],p[i])*s.diff(H,q[i])+
                   s.diff(densities[0],u[i])*s.diff(H,v[i])-s.diff(densities[0],v[i])*s.diff(H,u[i]) for i in range(2))
    check['local_energy_current']=s.simplify(derivative+current)==0
    check['common_phase_inversion_preserves_source']=all(s.simplify(hi.subs({q[0]:-q[0],q[1]:-q[1],p[0]:-p[0],p[1]:-p[1]},simultaneous=True)-hi)==0 for hi in h)
    check['kinetic_delay_backreaction']=s.simplify(-s.diff(sum(N[i]*p[i]**2/2 for i in range(2)),u[0])-g*N[0]*p[0]**2/2)==0
    # Two retained source profiles projected onto the same static Green
    # response. Self terms set each isolated clock; the cross term is mutual.
    ea,eb,aa,bb,ab=s.symbols('E_a E_b C_aa C_bb C_ab',positive=True)
    effective=ea+eb-g**2*(aa*ea**2+2*ab*ea*eb+bb*eb**2)/(2*k)
    check['mutual_clock_from_green_energy']=s.simplify(s.diff(effective,ea)-(1-g**2*(aa*ea+ab*eb)/k))==0
    w=ab/s.sqrt(aa*bb)
    check['normalized_participation_energy']=s.simplify(-g**2*ab*ea*eb/k+g**2*s.sqrt(aa*bb)*w*ea*eb/k)==0
    if not all(check.values()):raise AssertionError(check)
    return check
