"""Independent derivative, current, causality and weak-field controls."""
import numpy as np
from scipy.sparse import eye
from scipy.sparse.linalg import cg

from .coupled_returns import CoupledReturns,phase_addresses
from .continuum_geometry import recurrent_orbit,solve_delay,flux_observation
from .phase_field import step as old_phase_step

FIELDS=('phase','momentum','delay','delay_momentum')


def verify():
    d=recurrent_orbit((1009,)*3,8)
    model=CoupledReturns(d)
    state=model.vacuum()
    rng=np.random.default_rng(412)
    for name in FIELDS:
        value=getattr(state,name)
        value[model.active]=rng.normal(0,.02,size=np.sum(model.active))
    tangent=model.derivative(state)
    errors=[]
    for name,conjugate,sign in (('phase','momentum',-1),('momentum','phase',1),('delay','delay_momentum',-1),('delay_momentum','delay',1)):
        for index in (0,5,21):
            plus,minus=state.copy(),state.copy()
            getattr(plus,name)[index]+=1e-6
            getattr(minus,name)[index]-=1e-6
            observed=(model.energy(plus)-model.energy(minus))/2e-6
            errors.append(float(abs(observed-sign*getattr(tangent,conjugate)[index])))
    inside=d.arrivals<=4
    plus,minus=state.copy(),state.copy()
    for name in FIELDS:
        getattr(plus,name)[:]+=1e-6*getattr(tangent,name)
        getattr(minus,name)[:]-=1e-6*getattr(tangent,name)
    change=float(np.sum(model.density(plus)[inside]-model.density(minus)[inside])/2e-6)
    flux=sum(model.flux(state,inside))
    reversal=state.copy()
    for _ in range(50):model.step(reversal,.04)
    for _ in range(50):model.step(reversal,-.04)
    reverse_error=max(float(np.max(abs(getattr(reversal,n)-getattr(state,n)))) for n in FIELDS)
    registers=CoupledReturns(d,quantum=2**-32)
    exact=registers.quantize(state.copy());original=exact.copy()
    for _ in range(100):registers.step(exact,.04)
    for _ in range(100):registers.step(exact,-.04)
    exact_reversal=all(np.array_equal(getattr(exact,n),getattr(original,n)) for n in FIELDS)
    drifts=[]
    for dt in (.08,.04):
        trial=state.copy();initial=model.energy(trial);worst=0
        for _ in range(round(8/dt)):
            model.step(trial,dt)
            worst=max(worst,abs(model.energy(trial)/initial-1))
        drifts.append(worst)
    pulse=model.vacuum();pulse.phase[0]=.1
    outside_max=0.0
    for n in range(5):
        outside=d.arrivals>2*n
        for name in FIELDS:
            outside_max=max(outside_max,float(np.max(abs(getattr(pulse,name)[outside]),initial=0)))
        model.step(pulse,.06)
    line=recurrent_orbit((1009,),12)
    uncoupled=CoupledReturns(line,coupling=0)
    sample=uncoupled.vacuum()
    coordinate=phase_addresses(line)[:,0]
    selected=abs(coordinate)<=2
    sample.phase[selected]=rng.normal(size=np.sum(selected))
    sample.momentum[selected]=rng.normal(size=np.sum(selected))
    order=np.argsort(coordinate)
    old_phi,old_rate=old_phase_step(sample.phase[order],sample.momentum[order],1,.06)
    uncoupled.step(sample,.06)
    old_error=max(float(np.max(abs(old_phi-sample.phase[order]))),float(np.max(abs(old_rate-sample.momentum[order]))))
    # The same implemented coupled operator, with zero phase field, is used
    # for the retarded common-return response; no direct inverse is in step().
    pulse=model.vacuum();pulse.delay_momentum[0]=1
    total=np.zeros(len(d.arrivals));z=.98;dt=.1
    for n in range(1501):
        total+=dt*z**n*pulse.delay
        model.step(pulse,dt)
    _,L=d.operators();source=np.zeros(len(d.interior));source[0]=1
    target,code=cg(L+((1-z)**2/(z*dt**2))*eye(len(source)),source,rtol=1e-12,atol=1e-14)
    if code:raise RuntimeError('Green response control did not converge')
    retarded_error=float(np.max(abs(total[d.interior]-target)))
    large=recurrent_orbit((1009,)*3,40)
    green,residual=solve_delay(large)
    fluxes=flux_observation(large,green)
    # Normalize participation by the response at each owner, not a supplied
    # exponential distance. Cauchy-Schwarz gives 0<=w<=1 on this positive Green kernel.
    _,L=large.operators();coords=phase_addresses(large);active=large.interior
    weights=[]
    for depth in (0,4,8,12):
        index=int(np.flatnonzero(np.all(coords==[depth,0,0],axis=1))[0])
        local=int(np.flatnonzero(active==index)[0])
        source=np.zeros(len(active));source[local]=1
        response,code=cg(L,source,rtol=1e-11,atol=1e-13)
        if code:raise RuntimeError('Participation response did not converge')
        weights.append(dict(return_depth=depth,w=float(green[index]/np.sqrt(green[0]*response[local]))))
    checks=dict(hamiltonian_derivatives=max(errors)<1e-8,local_energy_flux=abs(change+flux)<1e-8,
                reversible_local_composition=reverse_error<1e-12,
                exact_register_reversal=exact_reversal,
                energy_error_second_order=3.5<drifts[0]/drifts[1]<4.5,
                finite_two_contact_cone=outside_max==0,
                old_phase_limit=old_error<1e-12,
                retarded_common_channel=retarded_error<1e-10,
                weak_field_inverse_square=abs(fluxes['measured_gradient_decay_exponent']-2)<.01 and fluxes['max_flux_balance_error']<1e-8,
                participation_from_return_response=abs(weights[0]['w']-1)<1e-10 and all(0<b['w']<a['w'] for a,b in zip(weights,weights[1:])))
    return dict(checks={k:bool(v) for k,v in checks.items()},maximum_derivative_error=max(errors),flux_balance_error=abs(change+flux),
                time_reversal_error=reverse_error,energy_drifts=drifts,causal_leak=outside_max,
                old_phase_error=old_error,retarded_resolvent_error=retarded_error,
                measured_gradient_exponent=fluxes['measured_gradient_decay_exponent'],
                normalized_participation=weights)
