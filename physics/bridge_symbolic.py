"""Exact identities used in the discrete-limit and interaction derivations."""

import sympy as s


def verify():
    angle,theta,delta,w,eta,amplitude,d=s.symbols("angle theta delta w eta amplitude d",real=True)
    checks={}
    eigenvalue=(s.exp(s.I*angle)+2+s.exp(-s.I*angle))/4
    checks["return_average_spectrum"]=s.trigsimp(s.expand_complex(eigenvalue)-s.cos(angle/2)**2)==0
    potential=1-s.cos(angle)
    central=(potential.subs(angle,angle+delta)-potential.subs(angle,angle-delta))/(2*delta)
    checks["central_contact_limit"]=s.trigsimp(s.expand_trig(central)-s.sin(angle)*s.sin(delta)/delta)==0
    phi=amplitude*(s.sin(theta)+s.sin(theta+delta))
    rate=amplitude*w*(s.cos(theta)+s.cos(theta+delta))
    grad=amplitude*eta*(-s.sin(theta)+s.sin(theta+delta))
    stress=(rate**2+grad**2-phi**2)/2
    average=s.integrate(s.expand_trig(stress),(theta,0,2*s.pi))/(2*s.pi)
    checks["mean_tail_force"]=s.simplify(s.trigsimp(average).subs(w*w,1-eta*eta)+
                                         amplitude**2*eta**2*s.cos(delta))==0
    force=64*eta**4/w**2*s.exp(-eta*d)*s.cos(delta)
    interaction=-64*eta**3/w**2*s.exp(-eta*d)*s.cos(delta)
    checks["interaction_potential_derivative"]=s.simplify(s.diff(interaction,d)-force)==0
    u,a=s.symbols("u a",real=True)
    overlap=(s.tanh(u+a)-s.tanh(u-a))*s.cosh(u+a)*s.cosh(u-a)-s.sinh(2*a)
    checks["initial_overlap_identity"]=s.simplify(overlap.rewrite(s.exp))==0
    epsilon,background,probe=s.symbols("epsilon background probe",real=True)
    checks["linearized_return_coupling"]=s.diff(s.sin(background+epsilon*probe),epsilon).subs(epsilon,0)==probe*s.cos(background)
    action,x,c=s.symbols("action x c",positive=True)
    energy=s.Function("E")(action)
    lapse=s.Function("N")(x)
    hamiltonian=lapse*energy
    checks["common_return_clock_coupling"]=s.simplify(s.diff(hamiltonian,action)-lapse*s.diff(energy,action))==0
    checks["common_return_force_per_mass"]=s.simplify(-s.diff(hamiltonian,x)/(energy/c**2)+c**2*s.diff(lapse,x))==0
    momentum=s.symbols("momentum",real=True)
    moving=lapse*s.sqrt(energy**2+c**2*momentum**2)
    checks["common_return_moving_clock"]=s.simplify(s.diff(moving,action)-
        lapse*energy*s.diff(energy,action)/s.sqrt(energy**2+c**2*momentum**2))==0
    E=s.symbols("positive_energy",positive=True)
    moving=lapse*s.sqrt(E**2+c**2*momentum**2)
    velocity=s.diff(moving,momentum)
    acceleration=s.diff(velocity,x)*velocity-s.diff(velocity,momentum)*s.diff(moving,x)
    checks["common_return_rest_acceleration"]=s.simplify(acceleration.subs(momentum,0)+
        lapse*c**2*s.diff(lapse,x))==0
    if not all(checks.values()): raise AssertionError(checks)
    return checks
