"""Algebraic consequences of the declared local return-response law."""

import sympy as s


def verify():
    z,m,l=s.symbols("z m l",positive=True)
    before,current=s.symbols("before current",real=True)
    following=2*current-before-l*current/m
    energy=lambda a,b: m*(a-b)**2/2+l*a*b/2
    resolvent=1/(l+(1-z)**2*m/z)
    checks={
        "two_slice_energy":s.expand(energy(following,current)-energy(current,before))==0,
        "abel_impulse_resolvent":s.simplify(((1-z)**2*m+z*l)*resolvent-z)==0,
        "zero_frequency_green_limit":s.simplify(s.limit(resolvent,z,1,dir="-")-1/l)==0,
    }
    a,b,h,kappa,g,source=s.symbols("a b h kappa g source",real=True)
    edge=kappa*(a-b)**2/2
    checks["common_shift_leaves_edge_energy"]=s.expand(edge.subs({a:a+h,b:b+h},simultaneous=True)-edge)==0
    H=kappa*l*a*a/2-g*source*a
    checks["stationary_source_response"]=s.simplify(s.diff(H,a).subs(a,g*source/(kappa*l)))==0
    checks["integrated_attractive_binding"]=s.simplify(H.subs(a,g*source/(kappa*l))+g*g*source*source/(2*kappa*l))==0
    # A test period with E(I) = 16 sin(I/16). The collective delay u is a
    # separate response variable; coupling its action is an explicit input.
    I,u=s.symbols("I u",real=True)
    E=16*s.sin(I/16)
    checks["test_clock_from_action"]=s.simplify(s.diff(E*(1-g*u),I)-(1-g*u)*s.diff(E,I))==0
    checks["probe_energy_clock_same_gradient"]=s.simplify(s.diff(E*(1-g*u),u)+g*E)==0
    d=s.symbols("d",integer=True,positive=True)
    r,r0,ell,mu,k=s.symbols("r r0 ell mu k",positive=True)
    # d > 2 is required for this potential with zero at infinity.
    potential=-k*r**(2-d)/(d-2)
    radial=ell*ell/(2*mu*r*r)+potential
    circular={ell**2:mu*k*r0**(4-d)}
    checks["gauss_central_force"]=s.simplify(-s.diff(potential,r)+k*r**(1-d))==0
    checks["circular_orbit_condition"]=s.simplify(s.diff(radial,r).subs(r,r0).subs(circular))==0
    checks["spatial_orbit_stability"]=s.simplify(s.diff(radial,r,2).subs(r,r0).subs(circular)-k*(4-d)*r0**(-d))==0
    # Energy outside a source: integral r^(d-1) |grad u|^2 dr.
    checks["tail_energy_antiderivative"]=s.simplify(s.diff(r**(2-d)/(2-d),r)-r**(1-d))==0
    if not all(checks.values()): raise AssertionError(checks)
    return checks


def dimension_selector():
    """Conditional selection, not a rewrite that constructs a three-dimensional form."""
    return [dict(dimension=d,finite_isolated_tail=d>2,
                 stable_spatial_circular_orbit=1<d<4,
                 selected=d>2 and 1<d<4) for d in range(1,7)]
