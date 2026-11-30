"""Exact algebra/calculus checks behind the written physical derivation.

This is symbolic verification with SymPy. It is not advertised as a Lean proof
of PDE existence, integration on tilted spacelike slices, or stability.
"""

import sympy as s


def verify():
    checks = {}
    a, w, x, t, f, g = s.symbols("a w x t f g", real=True)
    # phi=4 atan(z), z=f*g. f=sech(a*x), g=(a/w)*sin(w*t).
    # Differential identities are checked first, then the rational residual.
    profile = 1 / s.cosh(a*x)
    oscillation = a / w * s.sin(w*t)
    checks["profile_second_derivative"] = s.simplify(
        s.diff(profile, x, 2) - a*a*profile*(1-2*profile**2)) == 0
    checks["profile_gradient_square"] = s.simplify(
        s.diff(profile, x)**2 - a*a*profile**2*(1-profile**2)) == 0
    checks["oscillation_second_derivative"] = s.simplify(
        s.diff(oscillation, t, 2) + w*w*oscillation) == 0
    checks["oscillation_rate_square"] = s.trigsimp(
        s.diff(oscillation, t)**2 - (a*a-w*w*oscillation**2)) == 0
    z = f*g
    d = -(w*w+a*a)*f*g + 2*a*a*f**3*g
    zt2 = f*f*(a*a-w*w*g*g)
    zx2 = a*a*f*f*g*g*(1-f*f)
    residual = s.expand(d*(1+z*z)-2*z*(zt2-zx2)+z*(1-z*z))
    checks["breather_pde"] = s.factor(residual.subs(a*a, 1-w*w)) == 0

    eta = s.symbols("eta", positive=True)
    primitive = 8*eta*s.tanh(eta*x)
    density = 8*eta**2 / s.cosh(eta*x)**2
    checks["rest_energy_density"] = s.simplify(s.diff(primitive, x)-density) == 0
    integral = s.limit(primitive, x, s.oo) - s.limit(primitive, x, -s.oo)
    checks["rest_energy_integral"] = s.simplify(integral-16*eta) == 0

    u, g2, xx, tt, xt = s.symbols("u gamma2 Fxx Ftt Fxt")
    boosted_tt = g2*(u*u*xx-2*u*xt+tt)
    boosted_xx = g2*(xx-2*u*xt+u*u*tt)
    checks["lorentz_pde_covariance"] = s.simplify(
        (boosted_tt-boosted_xx).subs(g2, 1/(1-u*u))-(tt-xx)) == 0

    p,q,px,qx,Up,U,j,h = s.symbols("pi phi_x pi_x phi_xx Uprime U J h")
    acceleration = qx-Up
    checks["local_energy_balance"] = s.expand(
        p*acceleration+q*px+Up*p-(px*q+p*qx)) == 0
    stress_x = p*px+q*qx-Up*q
    checks["local_momentum_balance"] = s.expand(
        -acceleration*q-p*px+stress_x) == 0
    delta_p, delta_q = -q-x*acceleration, -p-x*px
    checks["boost_momentum_generator"] = s.expand(
        -delta_p*q-p*delta_q-(p*p+q*q+x*stress_x)) == 0
    delta_phi = -x*p
    checks["boost_energy_generator"] = s.expand(
        p*delta_p+q*delta_q+Up*delta_phi-(-2*p*q-x*(p*qx+q*px))) == 0
    # After integrating x*d_x(stress), the boundary term vanishes for a breather.
    stress = (p*p+q*q)/2-U
    checks["boost_integrated_inertia"] = s.expand(
        p*p+q*q-stress-((p*p+q*q)/2+U)) == 0
    checks["impulse_energy_balance"] = s.expand(
        ((p+j*h)**2-p*p)/2-(j*h*p+j*j*h*h/2)) == 0
    checks["impulse_momentum_balance"] = s.expand(
        -(p+j*h)*q+p*q+j*h*q) == 0

    E0, c, v = s.symbols("E0 c v", positive=True)
    gamma = 1/s.sqrt(1-v*v/(c*c))
    energy, momentum = gamma*E0, gamma*E0*v/(c*c)
    checks["energy_momentum_invariant"] = s.simplify(energy**2-c*c*momentum**2-E0**2) == 0
    checks["inertial_response_at_rest"] = s.simplify(s.diff(momentum, v).subs(v, 0)-E0/(c*c)) == 0
    checks["longitudinal_inertia"] = s.simplify(s.diff(momentum,v)-gamma**3*E0/(c*c)) == 0
    checks["work_velocity"] = s.simplify(s.diff(energy,v)/s.diff(momentum,v)-v) == 0
    checks["proper_clock"] = s.simplify(gamma*(1-v*v/(c*c))-1/gamma) == 0

    R,L,U = s.symbols("R L U", nonnegative=True)
    checks["directed_flow_invariant"] = s.expand(
        (R+L+U)**2-(R-L)**2-(4*R*L+2*U*(R+L)+U*U)) == 0
    energy_rest = 16*s.sqrt(1-w*w)
    action = 16*s.acos(w)
    checks["period_action_relation"] = s.simplify(s.diff(energy_rest,w)/s.diff(action,w)-w) == 0

    phase=s.symbols("phase",real=True)
    checks["periodic_potential_half_angle"] = s.trigsimp(1-s.cos(phase)-2*s.sin(phase/2)**2)==0
    checks["kink_energy_square"] = s.expand(q*q/2+2*h*h-((q-2*h)**2/2+2*q*h))==0
    primitive=-4*s.cos(phase/2)
    checks["kink_energy_integral"] = s.simplify(primitive.subs(phase,2*s.pi)-primitive.subs(phase,0)-8)==0
    C,L,Ic,flux=s.symbols("C L Ic flux",positive=True)
    speed=1/s.sqrt(L*C)
    frequency=s.sqrt(Ic/(C*flux))
    scale=flux*Ic*speed/frequency
    checks["physical_kinetic_coefficient"] = s.simplify(scale/(speed*frequency)-C*flux**2)==0
    checks["physical_gradient_coefficient"] = s.simplify(scale*speed/frequency-flux**2/L)==0
    checks["physical_potential_coefficient"] = s.simplify(scale*frequency/speed-flux*Ic)==0
    if not all(checks.values()):
        raise AssertionError({key:value for key,value in checks.items() if not value})
    return checks


if __name__ == "__main__":
    import json
    print(json.dumps(verify(),indent=2))
