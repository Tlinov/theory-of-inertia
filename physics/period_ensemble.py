"""Hamiltonian mutual returns on an arbitrary initial participation relation.

An oriented edge names a mutual participation, not a rod or a spatial cell.
No positions enter the law. A shared directed return measure is an explicitly
chosen one-dimensional kinematic sector. Incidence is held fixed until an
encounter; participation strengths and their conjugate continuations evolve.
"""

from dataclasses import dataclass
from functools import cached_property

import numpy as np
from scipy.integrate import solve_ivp

from .retained_period import RetainedPeriod


@dataclass(frozen=True)
class PeriodEnsemble:
    periods: tuple[RetainedPeriod,...]
    participations: tuple[tuple[int,int],...]
    coupling: float = 2e-5
    return_scale: float = 1.0
    transfer_unit: float = 1.0

    def __post_init__(self):
        if not self.periods or not self.participations:
            raise ValueError("At least one participation between periods is required")
        if self.coupling < 0 or self.return_scale <= 0 or self.transfer_unit <= 0:
            raise ValueError("Require nonnegative coupling and positive reference units")
        seen=set()
        for i,j in self.participations:
            if not (0<=i<len(self.periods) and 0<=j<len(self.periods)) or i==j:
                raise ValueError("Participation must connect two distinct existing periods")
            pair=tuple(sorted((i,j)))
            if pair in seen:
                raise ValueError("Duplicate mutual participation")
            seen.add(pair)

    @property
    def count(self):
        return len(self.periods)

    @property
    def edges(self):
        return len(self.participations)

    @cached_property
    def incidence(self):
        B=np.zeros((self.count,self.edges))
        for e,(i,j) in enumerate(self.participations):
            B[i,e],B[j,e]=-1,1
        return B

    @cached_property
    def endpoints(self):
        return np.array(self.participations,dtype=int).T

    @cached_property
    def rest_energies(self):
        return np.array([p.energy for p in self.periods])

    @cached_property
    def frequencies(self):
        return np.array([p.frequency for p in self.periods])

    def quantities(self,w,conjugate):
        w=np.asarray(w)
        if w.shape!=(self.edges,) or np.any(w<=0):
            raise ValueError("One positive value is required per mutual participation")
        edge_momentum=-w*np.asarray(conjugate)/self.return_scale
        momentum=self.incidence@edge_momentum
        energy=np.hypot(self.rest_energies,self.transfer_unit*momentum)
        alpha=np.zeros(self.count)
        i,j=self.endpoints
        np.add.at(alpha,i,self.coupling*w*energy[j])
        np.add.at(alpha,j,self.coupling*w*energy[i])
        lapse=1-alpha
        if np.min(lapse)<=0:
            raise ValueError("Renewal sum ceases to converge when retained fraction reaches one")
        velocity=lapse*self.transfer_unit**2*momentum/energy
        total=float(np.sum(energy)-self.coupling*np.sum(w*energy[i]*energy[j]))
        return dict(edge_momentum=edge_momentum,momentum=momentum,energy=energy,
                    lapse=lapse,velocity=velocity,total=total)

    def derivative(self,_reference_returns,state):
        m=self.edges
        w,conjugate=state[:m],state[m:2*m]
        obs=self.quantities(w,conjugate)
        vrel=self.incidence.T@obs["velocity"]
        i,j=self.endpoints
        inverse_gamma=self.rest_energies/obs["energy"]
        return np.r_[-w*vrel/self.return_scale,
                     self.coupling*obs["energy"][i]*obs["energy"][j]-vrel*obs["edge_momentum"]/w,
                     obs["lapse"]*inverse_gamma*self.frequencies,
                     inverse_gamma,obs["velocity"]]

    def kinetic_hessian(self,w,obs):
        c2=self.transfer_unit**2
        K=np.diag(obs["lapse"]*c2*self.rest_energies**2/obs["energy"]**3)
        for edge,(i,j) in enumerate(self.participations):
            K[i,j]=K[j,i]=-self.coupling*w[edge]*c2**2*obs["momentum"][i]*obs["momentum"][j]/(obs["energy"][i]*obs["energy"][j])
        # Convexity on physical node momenta; redundant edge momenta on a cycle
        # have a null direction and must not be mistaken for an instability.
        return K

    def separation(self,w):
        return -self.return_scale*np.log(w)

    def center_readout(self,w):
        centers=np.linalg.lstsq(self.incidence.T,self.separation(w),rcond=None)[0]
        residual=self.incidence.T@centers-self.separation(w)
        if np.max(abs(residual))>1e-10:
            raise ValueError("Initial participation has nonzero cycle closure in this 1D sector")
        return centers


def simulate_ensemble(model,participation,*,phases=None,duration=60,tolerance=2e-12,sample_step=.025):
    n,m=model.count,model.edges
    w=np.array(participation,dtype=float)
    if np.any(w>=1):
        raise ValueError("Initial periods must be distinct")
    phases=np.zeros(n) if phases is None else np.asarray(phases,dtype=float)
    if phases.shape!=(n,):
        raise ValueError("One phase per period is required")
    initial=np.r_[w,np.zeros(m),phases,np.zeros(n),model.center_readout(w)]
    initial_obs=model.quantities(w,np.zeros(m))
    if 2*model.coupling*initial_obs["total"]>=1:
        raise ValueError("Require 2*coupling*total_energy < 1 in the positive-clock ensemble sector")
    def encounter(t,state): return float(1-np.max(state[:m]))
    encounter.terminal=True
    encounter.direction=-1
    sol=solve_ivp(model.derivative,(0,duration),initial,rtol=tolerance,atol=tolerance/20,
                  dense_output=True,method="DOP853",max_step=.5,events=encounter)
    if not sol.success: raise RuntimeError(sol.message)
    t=np.linspace(0,sol.t[-1],round(sol.t[-1]/sample_step)+1)
    state=sol.sol(t)
    obs=[model.quantities(s[:m],s[m:2*m]) for s in state.T]
    energies=np.array([o["total"] for o in obs])
    momenta=np.array([o["momentum"] for o in obs])
    lapses=np.array([o["lapse"] for o in obs])
    centers=state[2*m+2*n:]
    selected=t<=.5
    accelerations=np.array([2*np.polynomial.polynomial.polyfit(t[selected],row[selected]-row[0],4)[2] for row in centers])
    shifts=(state[2*m:2*m+n,-1]-state[2*m:2*m+n,0])/(model.frequencies*state[2*m+n:2*m+2*n,-1])-1
    minimum_convexity=min(float(np.linalg.eigvalsh(model.kinetic_hessian(state[:m,k],obs[k]))[0]) for k in range(0,len(t),20))
    separation_error=np.max(abs(model.incidence.T@centers-model.separation(state[:m])))
    return dict(time=t,state=state,energy=energies,momentum=momenta,lapse=lapses,
                initial_accelerations=accelerations,accumulated_clock_shifts=shifts,
                energy_drift=float(np.max(abs(energies/energies[0]-1))),
                momentum_total_error=float(np.max(abs(np.sum(momenta,axis=1)))),
                separation_error=float(separation_error),minimum_kinetic_eigenvalue=minimum_convexity,
                termination="encounter" if sol.status==1 else "requested_interval")


def ensemble_clock_probe(model,w,period,displacement=1e-3):
    """Move one relational center; read the change of its held-period clock."""
    w=np.asarray(w)
    def clock(values):
        n,m=model.count,model.edges
        state=np.r_[values,np.zeros(m+3*n)]
        frequency=model.frequencies[period]
        def rate(t,y):
            state[2*m+period]=y[0]
            return [model.derivative(t,state)[2*m+period]]
        def complete(t,y): return y[0]-2*np.pi
        complete.terminal=True
        complete.direction=1
        sol=solve_ivp(rate,(0,4*np.pi/frequency),[0],events=complete,
                      rtol=1e-12,atol=1e-13,max_step=.25)
        return float((2*np.pi/frequency)/sol.t_events[0][0])
    d=model.incidence[period]
    plus=w*np.exp(-d*displacement/model.return_scale)
    minus=w*np.exp(d*displacement/model.return_scale)
    gradient=(clock(plus)-clock(minus))/(2*displacement)
    lapse=clock(w)
    return dict(clock_rate=lapse,gradient=gradient,acceleration=-lapse*model.transfer_unit**2*gradient)
