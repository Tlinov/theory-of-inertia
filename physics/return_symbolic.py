"""Independent differentiation of the mutual-return Hamiltonian."""

import sympy as s


def verify():
    a,load=s.symbols("alpha load",positive=True)
    E1,E2,g,w,L,c=s.symbols("E1 E2 g w L c",positive=True)
    p,pw=s.symbols("p pw",real=True)
    checks={}
    delay=1/(1-a)
    checks["renewal_fixed_point"]=s.factor(delay-1-a*delay)==0
    checks["renewal_clock_complement"]=s.factor(1/delay-(1-a))==0
    H0=E1+E2-g*w*E1*E2
    checks["left_clock_from_common_energy"]=s.diff(H0,E1)==1-g*w*E2
    checks["right_clock_from_common_energy"]=s.diff(H0,E2)==1-g*w*E1
    checks["reciprocal_cross_response"]=s.diff(H0,E1,E2)==-g*w
    e1=s.sqrt(E1**2+c**2*p**2)
    e2=s.sqrt(E2**2+c**2*p**2)
    N1,N2=1-g*w*e2,1-g*w*e1
    H=e1+e2-g*w*e1*e2
    v=N1*c**2*p/e1+N2*c**2*p/e2
    checks["relative_transfer_rate"]=s.simplify(s.diff(H,p)-v)==0
    checks["moving_clock_left"]=s.simplify(s.diff(H,E1)-N1*E1/e1)==0
    checks["moving_clock_right"]=s.simplify(s.diff(H,E2)-N2*E2/e2)==0
    Hw=H.subs(p,-w*pw/L)
    v_w=v.subs(p,-w*pw/L)
    wdot=-w*v_w/L
    pwdot=g*(e1*e2).subs(p,-w*pw/L)+v_w*pw/L
    checks["participation_hamilton_equation"]=s.simplify(s.diff(Hw,pw)-wdot)==0
    checks["conjugate_hamilton_equation"]=s.simplify(-s.diff(Hw,w)-pwdot)==0
    checks["derived_attractive_momentum_transfer"]=s.simplify(
        -(wdot*pw+w*pwdot)/L+g*w*(e1*e2).subs(p,-w*pw/L)/L)==0
    checks["canonical_return_coordinate"]=s.diff(-L*s.log(w),w)*(-w/L)==1
    q1,q2=s.symbols("q1 q2",positive=True)
    checks["composed_return_intervals_add"]=s.expand(s.expand_log(
        -L*s.log(q1*q2)+L*s.log(q1)+L*s.log(q2),force=True))==0
    r=s.symbols("r",real=True)
    Ns=1-g*s.exp(-r/L)*E2
    # Left x increases when separation r decreases.
    gradient_left=-s.diff(Ns,r)
    acceleration_left=(1-g*w*E2)*c**2*g*w*E2/L
    checks["rest_acceleration_clock_gradient"]=s.simplify(
        acceleration_left.subs(w,s.exp(-r/L))+Ns*c**2*gradient_left)==0
    local_p=s.symbols("P",real=True)
    local_eps=s.sqrt(E1**2+c**2*local_p**2)
    local_v=(1-g*w*E2)*c**2*local_p/local_eps
    checks["coordinate_inertial_response"]=s.simplify(
        1/s.diff(local_v,local_p).subs(local_p,0)-E1/((1-g*w*E2)*c**2))==0
    checks["energy_conservation"]=s.simplify(s.diff(Hw,w)*wdot+s.diff(Hw,pw)*pwdot)==0
    checks["relative_kinetic_hessian"]=s.simplify(s.diff(H,p,2)-
        (N1*c**2*E1**2/e1**3+N2*c**2*E2**2/e2**3-2*g*w*c**4*p**2/(e1*e2)))==0
    if not all(checks.values()):
        raise AssertionError(checks)
    return checks
