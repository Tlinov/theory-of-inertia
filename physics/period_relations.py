"""Two retained periods with dynamic mutual participation; no spatial mesh.

The state is (participation, conjugate momentum, two internal phases, two
kinematic clock readings). Isolated energies come from the established breather
action E(I)=16 sin(I/16), not from supplied particle masses. The new constitutive
rule is recursive retention alpha_i = coupling * participation * epsilon_j.
Its renewal sum gives N_i=1-alpha_i. Symmetric Hamiltonian integration then gives
H=epsilon_1+epsilon_2-coupling*participation*epsilon_1*epsilon_2.

Return separation -scale*log(participation) is an explicit relational kinematics:
successive independent participation ratios multiply, return intervals add.
This adiabatic closure does not generate topology, three-dimensional geometry,
or a retarded multi-period field; these are not silently supplied by a Grid.
"""

from dataclasses import dataclass
from functools import cached_property

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from .retained_period import RetainedPeriod
from .period_ensemble import PeriodEnsemble


@dataclass(frozen=True)
class MutualReturn:
    left: RetainedPeriod
    right: RetainedPeriod
    coupling: float = 2e-5
    return_scale: float = 1.0
    transfer_unit: float = 1.0

    @cached_property
    def ensemble(self):
        return PeriodEnsemble((self.left,self.right),((0,1),),self.coupling,
                              self.return_scale,self.transfer_unit)

    def quantities(self, participation, conjugate):
        obs=self.ensemble.quantities([participation],[conjugate])
        return obs["edge_momentum"][0],obs["energy"],obs["lapse"],obs["velocity"],obs["total"]

    def derivative(self, _reference_returns, state):
        return self.ensemble.derivative(_reference_returns,state)

    def separation(self, participation):
        return -self.return_scale*np.log(participation)


def simulate(model, *, participation=.2, relative_phase=0.0, duration=80.0,
             tolerance=2e-12, sample_step=.025):
    # Center readouts are integrals of the two transfer rates. Their arbitrary
    # origin is fixed only here; neither origin nor separation is read by RHS.
    if not 0 < participation < 1:
        raise ValueError("Initial state must contain two distinct periods")
    d0=model.separation(participation)
    initial=np.array([participation,0.0,0.0,relative_phase,0.0,0.0,-d0/2,d0/2])
    initial_energy=model.quantities(participation,0)[4]
    if model.coupling*initial_energy >= 1:
        raise ValueError("Require coupling*total_energy < 1 for the positive-clock sector")
    def encounter(_t,state):
        return 1-state[0]
    encounter.terminal=True
    encounter.direction=-1
    solution=solve_ivp(model.derivative,(0,duration),initial,method="DOP853",
                      rtol=tolerance,atol=tolerance/20,dense_output=True,max_step=.5,
                      events=encounter)
    if not solution.success:
        raise RuntimeError(solution.message)
    duration=float(solution.t[-1])
    times=np.linspace(0,duration,round(duration/sample_step)+1)
    states=solution.sol(times)
    observations=[model.quantities(*s[:2]) for s in states.T]
    energies=np.array([o[4] for o in observations])
    lapse=np.array([o[2] for o in observations])
    momenta=np.array([o[0] for o in observations])
    c2=model.transfer_unit**2
    rest=np.array([model.left.energy,model.right.energy])
    convexity=np.array([np.sum(o[2]*c2*rest**2/o[1]**3)-
                       2*model.coupling*s[0]*c2**2*o[0]**2/np.prod(o[1])
                       for s,o in zip(states.T,observations,strict=True)])
    # Consecutive signed returns are observed from the integrated phases.
    clocks=[]
    for side,period in enumerate((model.left,model.right)):
        phase=states[2+side]
        levels=np.arange(np.ceil((phase[0]+1e-9)/(2*np.pi)),
                         np.floor(phase[-1]/(2*np.pi))+1)*2*np.pi
        returns=[]
        for level in levels:
            j=int(np.searchsorted(phase,level))
            returns.append(brentq(lambda t: solution.sol(t)[2+side]-level,times[j-1],times[j],xtol=1e-12))
        if len(returns)<3:
            raise ValueError("Need at least three completed signed returns")
        returns=np.array(returns)
        kinematic=solution.sol(returns)[4+side]
        period_kinematic=float(np.mean(np.diff(kinematic)))
        clocks.append(dict(return_times=returns.tolist(),
                           reference_period=float(np.mean(np.diff(returns))),
                           kinematic_period=period_kinematic,
                           frequency_shift=(2*np.pi/period.frequency)/period_kinematic-1))
    window=times<=.5
    accelerations=[]
    for row in (6,7):
        coefficients=np.polynomial.polynomial.polyfit(times[window],states[row,window]-states[row,0],4)
        accelerations.append(float(2*coefficients[2]))
    p_slope=float(np.polynomial.polynomial.polyfit(times[window],momenta[window],4)[1])
    return dict(times=times,states=states,lapse=lapse,momenta=momenta,
                energies=energies,clocks=clocks,initial_accelerations=accelerations,
                measured_initial_force_left=-p_slope,
                minimum_relative_kinetic_convexity=float(np.min(convexity)),
                termination="encounter" if solution.status==1 else "requested_interval",
                energy_drift=float(np.max(abs(energies/energies[0]-1))),
                observer_separation_error=float(np.max(abs(states[7]-states[6]-model.separation(states[0])))))


def stationary_clock(model, participation, side, phase=0.0):
    """A period held at fixed participation, read by signed returns.

    Holding the relation does no translational work. This independent probe
    measures the clock field before a free center trajectory is compared to it.
    """
    state=np.array([participation,0.0,0.0,phase,0.0,0.0,0.0,0.0])
    isolated=(model.left,model.right)[side].frequency
    def rate(t,y):
        state[2+side]=y[0]
        return [model.derivative(t,state)[2+side]]
    def returned(t,y):
        return y[0]-(phase+2*np.pi)
    returned.terminal=True
    returned.direction=1
    sol=solve_ivp(rate,(0,4*np.pi/isolated),[phase],events=returned,
                  rtol=1e-12,atol=1e-13,max_step=.25)
    if len(sol.t_events[0])!=1:
        raise AssertionError("Probe failed to return")
    return float((2*np.pi/isolated)/sol.t_events[0][0])


def clock_gradient_probe(model, participation=.2, relative_phase=0.0, displacement=1e-3):
    near=participation*np.exp(displacement/model.return_scale)
    far=participation*np.exp(-displacement/model.return_scale)
    result=[]
    for side in (0,1):
        phase=relative_phase if side else 0.0
        clock=stationary_clock(model,participation,side,phase)
        d_dr=(stationary_clock(model,far,side,phase)-stationary_clock(model,near,side,phase))/(2*displacement)
        gradient=(-1 if side==0 else 1)*d_dr
        prediction=-clock*model.transfer_unit**2*gradient
        result.append(dict(measured_clock_rate=clock,measured_clock_gradient=gradient,
                           acceleration_from_clocks=prediction))
    return result
