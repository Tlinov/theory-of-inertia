"""A/B return correlations -> a finite phase-contact law -> integer wave memory.

No trigonometric force is used by ContactTable or IntegerPhaseMemory. The
contact law is constructed from binary cyclic shifts; sin is an external
continuum prediction in the verification script. The averaging is explicitly
an observer of many retained permutation branches, not a reversible bit map.
"""

from dataclasses import dataclass
from itertools import product

import numpy as np

from .phase_field import measure


def shift_by_adjacent_exchanges(bits, direction):
    """Literal A/B microsteps; neither bit values nor their counts are changed."""
    result=np.array(bits,copy=True)
    if direction==1:
        for i in range(len(bits)-1,0,-1): result[i-1],result[i]=result[i],result[i-1]
    elif direction==-1:
        for i in range(len(bits)-1): result[i],result[i+1]=result[i+1],result[i]
    elif direction!=0: raise ValueError("Only adjacent one-slot shifts")
    return result


def literal_branch_average(bits,depth):
    """Enumerate 4^depth preserved routes for a small independent witness."""
    total=np.zeros(len(bits),dtype=np.int64)
    for route in product((-1,0,0,1),repeat=depth):
        state=np.array(bits,copy=True)
        for direction in route: state=shift_by_adjacent_exchanges(state,direction)
        total+=state
    return total/(4**depth)


def folded_branch_average(values,depth):
    """Convolution of exactly the same shift routes, evaluated by Fourier power."""
    kernel=np.zeros(len(values))
    kernel[0]=.5
    kernel[1]=kernel[-1]=.25
    spectrum=np.fft.fft(values)
    return np.fft.ifft(spectrum*np.fft.fft(kernel)**depth).real


@dataclass(frozen=True)
class ContactTable:
    potential: np.ndarray
    restoring: np.ndarray
    binary: np.ndarray
    coarse: np.ndarray
    depth: int

    @classmethod
    def from_binary_returns(cls,size):
        if size<5: raise ValueError("At least five phase slots required")
        bits=(np.arange(size)<size//2).astype(np.int64)
        # Exact zero-mean integer distinction; odd natural lengths work too.
        distinction=size*bits-int(bits.sum())
        depth=int(np.ceil(size**2*np.log(size)/16))
        coarse=folded_branch_average(distinction,depth)
        correlation=np.fft.ifft(abs(np.fft.fft(coarse))**2).real
        potential=1-correlation/correlation[0]
        delta=2*np.pi/size
        restoring=(np.roll(potential,-1)-np.roll(potential,1))/(2*delta)
        return cls(potential,restoring,bits,coarse,depth)

    def force(self,phase):
        # Periodic interpolation is part of the declared coarse observation.
        position=np.remainder(phase,2*np.pi)*len(self.restoring)/(2*np.pi)
        lower=np.floor(position).astype(np.int64)
        fraction=position-lower
        return (1-fraction)*self.restoring[lower%len(self.restoring)]+fraction*self.restoring[(lower+1)%len(self.restoring)]


@dataclass
class IntegerPhaseMemory:
    previous: np.ndarray
    current: np.ndarray
    epsilon: float
    dx: float
    dt: float
    contact: ContactTable

    def kick(self,current):
        field=self.epsilon*current
        acceleration=(np.roll(field,-1)-2*field+np.roll(field,1))/self.dx**2-self.contact.force(field)
        kick=np.rint(self.dt**2/self.epsilon*acceleration)
        if np.max(np.abs(kick))>2**60: raise OverflowError("Phase kick exceeds integer register")
        return kick.astype(np.int64)

    def next_slice(self):
        if max(np.max(abs(self.current)),np.max(abs(self.previous)))>2**59:
            raise OverflowError("Phase register overflow")
        return 2*self.current-self.previous+self.kick(self.current)

    def forward(self):
        self.previous,self.current=self.current,self.next_slice()

    def backward(self):
        self.previous,self.current=2*self.previous-self.current+self.kick(self.previous),self.previous

    def field_and_rate(self):
        following=self.next_slice()
        return self.epsilon*self.current,self.epsilon*(following-self.previous)/(2*self.dt)


def simulate_integer(grid,initial,previous,duration,contact,epsilon,dt_ratio=.2,
                     record_field=False,sample_every=10):
    dt=dt_ratio*grid.dx
    count=round(duration/dt)
    if not np.isclose(count*dt,duration): raise ValueError("Duration not divisible by dt")
    state=IntegerPhaseMemory(np.rint(previous/epsilon).astype(np.int64),
                             np.rint(initial/epsilon).astype(np.int64),epsilon,grid.dx,dt,contact)
    initial_state=(state.previous.copy(),state.current.copy())
    samples=[];fields=[]
    for i in range(count+1):
        if i%sample_every==0 or i==count:
            phi,rate=state.field_and_rate()
            samples.append(dict(time=i*dt,**measure(grid.x,phi,rate,grid.dx)))
            if record_field: fields.append(phi.copy())
        if i<count: state.forward()
    data={k:np.asarray([s[k] for s in samples]) for k in samples[0]}
    data["final_phi"],data["final_rate"]=state.field_and_rate()
    if record_field: data["field"]=np.asarray(fields)
    # Reversibility of every actual integer step, including force-table lookup
    # and rounding; reconstruct the initial two slices exactly.
    for _ in range(count): state.backward()
    data["exact_reverse"]=bool(np.array_equal(state.previous,initial_state[0])
                               and np.array_equal(state.current,initial_state[1]))
    return data


def binary_packet(x,dx,width=1.25,rate_max=3.2):
    """Localized initial rate from retained +/-1,0,0 paths; no breather formula."""
    seed=np.zeros(len(x));seed[np.argmin(abs(x))]=1
    depth=round(2*width**2/dx**2)
    packet=folded_branch_average(seed,depth)
    return rate_max*packet/packet.max()
