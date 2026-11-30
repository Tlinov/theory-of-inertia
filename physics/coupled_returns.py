"""One local Hamiltonian for retained phase, collective delay and radiation.

The adjacency records return participations. No pair force, radial potential,
phase-specific collision rule, or w=1 event is read by the evolution law.
The lapse law N=exp(-g u) and the quadratic common-return energy are explicit
constitutive choices, not consequences of merely naming four binary arrows.
"""

from dataclasses import dataclass
import numpy as np

from .continuum_geometry import recurrent_orbit


@dataclass
class ReturnState:
    phase: np.ndarray
    momentum: np.ndarray
    delay: np.ndarray
    delay_momentum: np.ndarray
    escaped_energy: float = 0.0

    def copy(self):
        return ReturnState(*(v.copy() for v in (self.phase,self.momentum,self.delay,self.delay_momentum)),
                           self.escaped_energy)


class CoupledReturns:
    def __init__(self,domain,coupling=.05,stiffness=1.0,absorber_width=0,absorber_strength=.7,quantum=0.0):
        if coupling<0 or stiffness<=0: raise ValueError("Require g>=0 and kappa>0")
        self.domain=domain
        self.g=coupling
        self.kappa=stiffness
        if quantum<0 or quantum and np.frexp(quantum)[0]!=.5:
            raise ValueError("A register quantum must be a power of two")
        self.quantum=quantum
        self.A=domain.adjacency
        self.degree=np.asarray(self.A.sum(axis=1)).ravel()
        self.active=~domain.boundary
        self._flux_cuts={}
        radius=int(np.max(domain.arrivals))
        if not 0<=absorber_width<radius: raise ValueError("Absorber must leave an interior")
        self.loss=(absorber_strength*np.maximum(0,(domain.arrivals-radius+absorber_width)/absorber_width)**2
                   if absorber_width else np.zeros(len(domain.arrivals)))

    def vacuum(self):
        return ReturnState(*(np.zeros(len(self.degree)) for _ in range(4)))

    def quantize(self,state):
        if self.quantum:
            for name in ('phase','momentum','delay','delay_momentum'):
                value=getattr(state,name)
                value[:]=np.rint(value/self.quantum)*self.quantum
        return state

    def shift(self,target,increment):
        if self.quantum:
            increment=np.rint(increment/self.quantum)*self.quantum
            if np.max(abs(target+increment))/self.quantum>=2**51:
                raise OverflowError("Return register exceeds its exactly represented integer range")
        target+=increment

    def laplacian(self,x):
        return self.degree*x-self.A@x

    def lapse(self,state):
        return np.exp(-self.g*state.delay)

    def phase_potential(self,phase):
        bonds=self.degree*phase**2-2*phase*(self.A@phase)+self.A@(phase**2)
        return 1-np.cos(phase)+.25*bonds

    def density(self,state):
        N=self.lapse(state)
        h=.5*state.momentum**2+self.phase_potential(state.phase)
        u=state.delay
        bonds=self.degree*u**2-2*u*(self.A@u)+self.A@(u**2)
        return N*h+.5*state.delay_momentum**2+.25*self.kappa*bonds

    def energy(self,state):
        return float(np.sum(self.density(state)))

    def derivative(self,state):
        """Continuous Hamiltonian tangent used only for independent diagnostics."""
        N=self.lapse(state)
        tangent=self.vacuum()
        grad,force=self.potential_derivatives(state)
        tangent.phase=N*state.momentum
        tangent.momentum=-np.where(self.active,grad,0)
        tangent.delay=state.delay_momentum.copy()
        tangent.delay_momentum=np.where(self.active,force,0)+self.g*N*.5*state.momentum**2
        return tangent

    def potential_derivatives(self,state):
        phi,u=state.phase,state.delay
        N=self.lapse(state)
        grad=N*np.sin(phi)+.5*((N*self.degree+self.A@N)*phi-N*(self.A@phi)-self.A@(N*phi))
        force=self.g*N*self.phase_potential(phi)-self.kappa*self.laplacian(u)
        return grad,force

    def potential_step(self,state,duration):
        grad,force=self.potential_derivatives(state)
        self.shift(state.momentum,-duration*np.where(self.active,grad,0))
        self.shift(state.delay_momentum,duration*np.where(self.active,force,0))

    def phase_kinetic_step(self,state,duration):
        N=self.lapse(state)
        self.shift(state.phase,duration*N*state.momentum)
        # Backreaction of the phase kinetic energy on the same delay owner.
        self.shift(state.delay_momentum,duration*self.g*N*.5*state.momentum**2)

    def absorb(self,state,duration):
        if not np.any(self.loss): return
        if self.quantum: raise ValueError("Exact reversible registers use a closed return domain")
        factor=np.exp(-duration*self.loss)
        lost=.5*(1-factor**2)*(self.lapse(state)*state.momentum**2+state.delay_momentum**2)
        state.escaped_energy+=float(np.sum(lost))
        state.momentum*=factor
        state.delay_momentum*=factor

    def step(self,state,duration):
        """C/2 B/2 A B/2 C/2: symmetric composition of local shears.

        With quantum=0 each substep is an exact Hamiltonian flow. A nonzero
        quantum gives reversible integer translations on prepared registers;
        these rounded translations do not exactly conserve the smooth H.

        A complete step has two neighbor-reading kicks, hence at most two
        continuation edges of dependency. Duration is a model return unit.
        The open-boundary absorber, when requested, has a separate energy ledger.
        """
        self.absorb(state,duration/2)
        self.potential_step(state,duration/2)
        self.phase_kinetic_step(state,duration/2)
        self.shift(state.delay,duration*state.delay_momentum)
        self.phase_kinetic_step(state,duration/2)
        self.potential_step(state,duration/2)
        self.absorb(state,duration/2)

    def flux(self,state,inside):
        """Instantaneous Hamiltonian energy current out of a selected region."""
        key=inside.tobytes()
        if key not in self._flux_cuts:
            edges=self.A.tocoo()
            selected=inside[edges.row]&~inside[edges.col]
            self._flux_cuts[key]=edges.row[selected],edges.col[selected]
        i,j=self._flux_cuts[key]
        N=self.lapse(state)
        # Bond energy is allocated by its owner lapse N_i and N_j. This is
        # the exact graph counterpart of -N^2*pi*grad(phi)-kappa*p*grad(u).
        phase=-.5*(state.phase[j]-state.phase[i])*N[i]*N[j]*(state.momentum[i]+state.momentum[j])
        delay=-.5*self.kappa*(state.delay[j]-state.delay[i])*(state.delay_momentum[i]+state.delay_momentum[j])
        return float(np.sum(phase)),float(np.sum(delay))


def phase_addresses(domain):
    labels=domain.phase_states.copy().astype(float)
    for j,width in enumerate(domain.period_lengths):
        labels[:,j]=np.where(labels[:,j]>width/2,labels[:,j]-width,labels[:,j])
    return labels


def pair_preparation(model,*,amplitude=3.0,width=3.0,separation=12,velocity=.1,relative_phase=0):
    """Initial packet preparation, separate from the coordinate-free step law.

    The two tested phases are opposite signed states of the same finite-energy
    preparation, not a collision instruction. Other phases need evolved clocks.
    """
    if relative_phase not in (0,np.pi): raise ValueError("Prepare phases 0 or pi")
    x=phase_addresses(model.domain)
    state=model.vacuum()
    for center,speed,sign in ((-separation/2,velocity,1),(separation/2,-velocity,1 if relative_phase==0 else -1)):
        r2=np.sum((x-np.array([center,0,0]))**2,axis=1)
        packet=sign*amplitude*np.exp(-r2/width**2)
        packet[model.domain.boundary]=0
        state.phase+=packet
        state.momentum+=speed*2*(x[:,0]-center)*packet/width**2
    return model.quantize(state)


def collision_observation(model,state,core_depth=14):
    x=phase_addresses(model.domain)
    rho=model.density(state)
    inside=model.domain.arrivals<=core_depth
    left=inside&(x[:,0]<0)
    right=inside&(x[:,0]>0)
    left_center=float(np.sum(x[left,0]*rho[left])/np.sum(rho[left]))
    right_center=float(np.sum(x[right,0]*rho[right])/np.sum(rho[right]))
    near=np.abs(x[:,0])<=2
    flux=model.flux(state,inside)
    compact=[]
    for side in (left,right):
        peak=int(np.argmax(np.where(side,rho,-np.inf)))
        region=side&(np.sum(abs(x-x[peak]),axis=1)<=6)
        energy=float(np.sum(rho[region]))
        signal=float(np.sum(state.phase[region]*rho[region])/energy)
        compact.append((energy,signal))
    return dict(energy=float(np.sum(rho)),escaped=state.escaped_energy,
                core_energy=float(np.sum(rho[inside])),half_energy_centroid_gap=right_center-left_center,
                central_slab_fraction=float(np.sum(rho[inside&near])/np.sum(rho[inside])),
                central_ball_fraction=float(np.sum(rho[model.domain.arrivals<=6])/np.sum(rho[inside])),
                central_ball_energy=float(np.sum(rho[model.domain.arrivals<=6])),
                left_core_energy=compact[0][0],left_core_signal=compact[0][1],
                right_core_energy=compact[1][0],right_core_signal=compact[1][1],
                phase_flux=flux[0],delay_flux=flux[1],center_phase=float(state.phase[model.domain.source]),
                minimum_lapse=float(np.min(model.lapse(state))))
