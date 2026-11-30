"""Moving retained periods coupled to the local four-contact return channel.

The particle positions use primitive A3 inventory coordinates. The kinetic
metric is read from the actual return generators. A compact shape both deposits
energy and samples delay; gradients differentiate that same shape. The only
elliptic solve prepares an optional stationary initial field, never a timestep.
"""
from dataclasses import dataclass
from itertools import product

import numpy as np
from scipy.optimize import root
from scipy.sparse.linalg import cg

from .continuum_geometry import contact_metric


@dataclass
class MovingReturns:
    position: np.ndarray
    momentum: np.ndarray
    phase: np.ndarray
    kinematic_time: np.ndarray
    delay: np.ndarray
    delay_momentum: np.ndarray

    def copy(self):
        return MovingReturns(*(getattr(self,name).copy() for name in self.__dataclass_fields__))


class ContactShape:
    """C2 compact cardinal shape on the derived primitive return addresses."""
    def __init__(self,domain,width=2):
        if type(width) is not int or width<1:
            raise ValueError('Shape width must be a positive number of returns')
        self.width=width
        labels=domain.phase_states.copy()
        for j,p in enumerate(domain.period_lengths):
            labels[:,j]=np.where(labels[:,j]>p//2,labels[:,j]-p,labels[:,j])
        self.labels=labels[:,:-1]
        self.lookup={tuple(x):i for i,x in enumerate(self.labels)}
        self.offsets=np.array(list(product(range(-2*width+1,2*width+1),repeat=self.labels.shape[1])))
        self.boundary=domain.boundary
        self.cells={}

    def at(self,positions):
        base=np.floor(positions).astype(int)
        indices=[]
        for cell in base:
            key=tuple(cell)
            if key not in self.cells:
                try:ids=np.array([self.lookup[tuple(x)] for x in cell+self.offsets],dtype=int)
                except KeyError as error:raise ValueError('Period left the return observation domain') from error
                if np.any(self.boundary[ids]):raise ValueError('Period shape reached the grounded boundary')
                self.cells[key]=ids
            indices.append(self.cells[key])
        indices=np.array(indices)
        locations=base[:,None,:]+self.offsets[None,:,:]
        delta=(positions[:,None,:]-locations)/self.width
        r=abs(delta)
        values=np.where(r<1,2/3-r*r+.5*r**3,np.where(r<2,(2-r)**3/6,0))/self.width
        slopes=np.sign(delta)*np.where(r<1,-2*r+1.5*r*r,np.where(r<2,-.5*(2-r)**2,0))/self.width**2
        weights=np.prod(values,axis=2)
        gradient=np.empty_like(delta)
        for axis in range(delta.shape[2]):
            other=[j for j in range(delta.shape[2]) if j!=axis]
            gradient[:,:,axis]=slopes[:,:,axis]*np.prod(values[:,:,other],axis=2)
        return indices,weights,gradient


class ReturnParticles:
    def __init__(self,domain,periods,coupling=.4,stiffness=1.0,shape_width=2):
        if coupling<0 or stiffness<=0:raise ValueError('Require g>=0 and kappa>0')
        self.domain=domain
        self.periods=tuple(periods)
        self.rest=np.array([p.energy for p in periods])
        self.frequency=np.array([p.frequency for p in periods])
        self.g=coupling
        self.kappa=stiffness
        self.metric=contact_metric(domain)
        self.covariant_metric=np.linalg.inv(self.metric)
        self.shape=ContactShape(domain,shape_width)
        self.A=domain.adjacency
        self.degree=np.asarray(self.A.sum(axis=1)).ravel()
        self.active=~domain.boundary
        self.worst_midpoint_residual=0.0

    def energy_and_inverse_gamma(self,momentum):
        energy=np.sqrt(self.rest**2+np.einsum('ni,ij,nj->n',momentum,self.metric,momentum))
        return energy,self.rest/energy

    def particle_quantities(self,position,momentum,field):
        indices,weights,gradient=self.shape.at(position)
        sampled=field[indices]
        lapse=1-self.g*np.sum(weights*sampled,axis=1)
        if np.min(lapse)<=0:raise ValueError('Evolution reached the zero-clock boundary')
        energy,inverse_gamma=self.energy_and_inverse_gamma(momentum)
        velocity=lapse[:,None]*(momentum@self.metric)/energy[:,None]
        force=self.g*energy[:,None]*np.einsum('ni,nij->nj',sampled,gradient)
        clocks=lapse*self.frequency*inverse_gamma
        return dict(indices=indices,weights=weights,gradient=gradient,lapse=lapse,
                    energy=energy,inverse_gamma=inverse_gamma,velocity=velocity,force=force,clocks=clocks)

    def deposit(self,quantities):
        field=np.zeros(len(self.degree))
        np.add.at(field,quantities['indices'].ravel(),
                  (self.g*quantities['energy'][:,None]*quantities['weights']).ravel())
        return field

    def laplacian(self,field):return self.degree*field-self.A@field

    def initial(self,positions,*,momentum=None,phases=None,stationary=True):
        positions=np.asarray(positions,dtype=float)
        if positions.shape!=(len(self.periods),self.metric.shape[0]):
            raise ValueError('One primitive-coordinate position per retained period is required')
        state=MovingReturns(positions.copy(),np.zeros_like(positions) if momentum is None else np.array(momentum,dtype=float),
                            np.zeros(len(self.periods)) if phases is None else np.array(phases,dtype=float),
                            np.zeros(len(self.periods)),np.zeros(len(self.degree)),np.zeros(len(self.degree)))
        if stationary:
            q=self.particle_quantities(state.position,state.momentum,state.delay)
            source=self.deposit(q)
            _,L=self.domain.operators()
            field,code=cg(self.kappa*L,source[self.domain.interior],rtol=2e-12,atol=1e-14,maxiter=4000)
            if code:raise RuntimeError('Stationary preparation did not converge')
            state.delay[self.domain.interior]=field
        return state

    def energy(self,state):
        q=self.particle_quantities(state.position,state.momentum,state.delay)
        return float(np.dot(q['lapse'],q['energy'])+.5*np.dot(state.delay_momentum,state.delay_momentum)
                     +.5*self.kappa*np.dot(state.delay,self.laplacian(state.delay)))

    def step(self,state,dt):
        """Local field kicks around a symplectic particle midpoint flow.

        The mixed Hamiltonian N(X,u)*epsilon(P,I) is nonseparable. Its implicit
        midpoint uses the same X,P for force, clock and field backreaction.
        Field propagation reads neighbors twice per completed split step.
        """
        state.delay_momentum[self.active]-=.5*dt*self.kappa*self.laplacian(state.delay)[self.active]
        state.delay+=.5*dt*state.delay_momentum
        x0,p0=state.position.copy(),state.momentum.copy()
        count=len(self.periods)
        def residual(flat):
            x,p=flat.reshape(2,count,-1)
            q=self.particle_quantities((x0+x)/2,(p0+p)/2,state.delay)
            return np.r_[(x-x0-dt*q['velocity']).ravel(),(p-p0-dt*q['force']).ravel()]
        q0=self.particle_quantities(x0,p0,state.delay)
        guess=np.r_[(x0+dt*q0['velocity']).ravel(),(p0+dt*q0['force']).ravel()]
        solution=root(residual,guess,method='hybr',options={'xtol':1e-10})
        error=float(np.max(abs(residual(solution.x))))
        self.worst_midpoint_residual=max(self.worst_midpoint_residual,error)
        if error>1e-11:raise RuntimeError(f'Particle midpoint residual {error}')
        state.position,state.momentum=solution.x.reshape(2,count,-1).copy()
        q=self.particle_quantities((x0+state.position)/2,(p0+state.momentum)/2,state.delay)
        state.phase+=dt*q['clocks']
        state.kinematic_time+=dt*q['inverse_gamma']
        state.delay_momentum+=dt*self.deposit(q)
        state.delay+=.5*dt*state.delay_momentum
        state.delay_momentum[self.active]-=.5*dt*self.kappa*self.laplacian(state.delay)[self.active]

    def distances(self,state):
        displacement=state.position[:,None,:]-state.position[None,:,:]
        return np.sqrt(np.maximum(0,np.einsum('nmi,ij,nmj->nm',displacement,self.covariant_metric,displacement)))

    def observation(self,state):
        q=self.particle_quantities(state.position,state.momentum,state.delay)
        return dict(positions=state.position.tolist(),momenta=state.momentum.tolist(),phases=state.phase.tolist(),
                    kinematic_times=state.kinematic_time.tolist(),lapse=q['lapse'].tolist(),
                    distances=self.distances(state).tolist(),energy=self.energy(state))


def run(model,state,duration,dt=.12,sample_interval=.6):
    initial=model.energy(state)
    records=[]
    steps=round(duration/dt);stride=max(1,round(sample_interval/dt))
    for step in range(steps+1):
        if step%stride==0 or step==steps:
            records.append(dict(time=step*dt,**model.observation(state)))
        if step<steps:model.step(state,dt)
    clocks=[]
    times=np.array([r['time'] for r in records])
    for i,period in enumerate(model.periods):
        phase=np.array([r['phases'][i] for r in records])
        kin=np.array([r['kinematic_times'][i] for r in records])
        levels=np.arange(np.floor(phase[0]/(2*np.pi))+1,np.floor(phase[-1]/(2*np.pi))+1)*2*np.pi
        returns=np.interp(levels,phase,times)
        kin_returns=np.interp(levels,phase,kin)
        clocks.append(dict(returns=returns.tolist(),kinematic_return_interval=float(np.mean(np.diff(kin_returns))) if len(returns)>1 else None,
                           mean_lapse_from_returns=float((2*np.pi/period.frequency)/np.mean(np.diff(kin_returns))) if len(returns)>1 else None,
                           phase_per_kinematic_time=float((phase[-1]-phase[0])/(period.frequency*(kin[-1]-kin[0])))))
    return dict(trace=records,clocks=clocks,dt=dt,duration=steps*dt,
                relative_energy_error=max(abs(r['energy']/initial-1) for r in records),
                minimum_lapse=min(min(r['lapse']) for r in records),midpoint_residual=model.worst_midpoint_residual)
