"""Independent checks for the moving-period/retarded-channel coupling."""
from collections import deque

import numpy as np
import sympy as s

from .continuum_geometry import contact_return_orbit
from .continuum_particles import ReturnParticles,run
from .retained_period import RetainedPeriod


def symbolic():
    r=s.symbols('r',positive=True,integer=True)
    a,b,c,d=s.symbols('a b c d',real=True)
    shell=12+24*(r-1)+4*(r-1)*(r-2)+6*(r-1)**2
    one_root=(r+2)*(r+1)/2+2*r*(r+1)+r*(r-1)/2
    x=s.Matrix([a,b,c,d])
    roots=s.Matrix([[int(k==i)-int(k==j) for k in range(4)] for i in range(4) for j in range(4) if i!=j])
    energy,g,omega,N,p=s.symbols('E g omega N p',positive=True)
    eps=s.sqrt(energy**2+p**2)
    checks=dict(shell_count=s.expand(shell-(10*r**2+2))==0,
                cut_count=s.expand(12*one_root-12*(3*r**2+3*r+1))==0,
                symmetric_root_metric=roots.T*roots==8*s.eye(4)-2*s.ones(4),
                metric_on_conserved_plane=s.expand((x.T*(roots.T*roots)*x)[0]-8*(x.T*x)[0]+2*(a+b+c+d)**2)==0,
                clock=s.simplify(s.diff(N*eps,energy)*omega-N*energy*omega/eps)==0,
                momentum=s.simplify(s.diff(N*eps,p)-N*p/eps)==0,
                energy_source=s.diff((1-g*a)*eps,a)==-g*eps)
    if not all(checks.values()):raise AssertionError(checks)
    return checks


def verify():
    domain=contact_return_orbit(12)
    period=RetainedPeriod.from_frequency(.6)
    model=ReturnParticles(domain,[period],coupling=.12,shape_width=1)
    state=model.initial([[.25,-.3,.1]],momentum=[[.03,-.02,.01]])
    rng=np.random.default_rng(99)
    state.delay[model.active]+=.002*rng.standard_normal(np.sum(model.active))
    state.delay_momentum[model.active]=.002*rng.standard_normal(np.sum(model.active))
    q=model.particle_quantities(state.position,state.momentum,state.delay)
    source=model.deposit(q)
    errors=[]
    for name,expected in (('position',-q['force']),('momentum',q['velocity'])):
        for axis in range(3):
            high,low=state.copy(),state.copy()
            getattr(high,name)[0,axis]+=1e-5
            getattr(low,name)[0,axis]-=1e-5
            errors.append(abs((model.energy(high)-model.energy(low))/2e-5-expected[0,axis]))
    for index in q['indices'][0][::8]:
        high,low=state.copy(),state.copy()
        high.delay[index]+=1e-5;low.delay[index]-=1e-5
        expected=model.kappa*model.laplacian(state.delay)[index]-source[index]
        errors.append(abs((model.energy(high)-model.energy(low))/2e-5-expected))
    reversal=state.copy()
    for _ in range(20):model.step(reversal,.08)
    for _ in range(20):model.step(reversal,-.08)
    reverse_error=max(float(np.max(abs(getattr(reversal,k)-getattr(state,k)))) for k in state.__dataclass_fields__)
    drifts=[run(model,state.copy(),3.2,dt=dt,sample_interval=dt)['relative_energy_error'] for dt in (.16,.08)]

    # A remote period cannot read a source change before the channel has
    # reached its compact footprint. The source starts unprepared (u=p=0).
    domain=contact_return_orbit(24)
    base=ReturnParticles(domain,[period,period],coupling=.12,shape_width=1)
    changed=ReturnParticles(domain,[RetainedPeriod.from_frequency(.4),period],coupling=.12,shape_width=1)
    a=base.initial([[-7,0,0],[7,0,0]],stationary=False)
    b=changed.initial(a.position,stationary=False)
    ids,weights,_=base.shape.at(a.position)
    start=ids[0][weights[0]>0];target=ids[1][weights[1]>0]
    distance=np.full(len(domain.arrivals),-1,dtype=int);distance[start]=0
    pending=deque(start.tolist())
    while pending:
        i=pending.popleft()
        for j in domain.adjacency.indices[domain.adjacency.indptr[i]:domain.adjacency.indptr[i+1]]:
            if distance[j]<0:distance[j]=distance[i]+1;pending.append(int(j))
    gap=int(np.min(distance[target]))
    causal=[]
    for n in range(51):
        delta=abs(a.phase[1]-b.phase[1])
        causal.append(dict(step=n,remote_phase_difference=float(delta)))
        base.step(a,.12);changed.step(b,.12)
    early=max(r['remote_phase_difference'] for r in causal if 2*r['step']<gap)
    late=max(r['remote_phase_difference'] for r in causal)
    checks=dict(adjoint_particle_field_coupling=max(errors)<1e-8,
                shape_partition=abs(float(np.sum(q['weights']))-1)<1e-13,
                shape_gradient_partition=float(np.max(abs(np.sum(q['gradient'],axis=1))))<1e-13,
                symmetric_midpoint_reversal=reverse_error<1e-11,
                split_second_order=3.3<drifts[0]/drifts[1]<4.5,
                remote_clock_initially_unaffected=early==0,
                remote_clock_later_responds=late>0)
    return dict(checks={k:bool(v) for k,v in checks.items()},maximum_derivative_error=float(max(errors)),
                reversal_error=reverse_error,energy_drifts=drifts,midpoint_residual=model.worst_midpoint_residual,
                causal=dict(footprint_gap=gap,early_difference=early,late_difference=late,trace=causal),
                scope='Compact retained-body coupling; the microscopic field itself has two neighbor reads per split step')
