"""Distances, local waves and steady flux read from recurrent continuations.

No r(w), coordinate norm or spatial dimension enters the propagation/Poisson
operators. The contact builder derives its generators from redistribution among
four contact types. Other recurrent-generator families remain dimensional
controls. Identifying the contact inventory space with physical space is an
explicit interpretation, not a consequence of its rank alone.
"""

from collections import deque
from dataclasses import dataclass
from itertools import product

import numpy as np
from scipy.sparse import csr_matrix,diags
from scipy.sparse.linalg import cg


# Same order as theory.md, section 1.1; dimension is not an input here.
CONTACT_TYPES=('11','00','10','01')


def contact_generators():
    from itertools import combinations
    return tuple(tuple(int(k==i)-int(k==j) for k in range(len(CONTACT_TYPES)))
                 for i,j in combinations(range(len(CONTACT_TYPES)),2))


def contact_return_orbit(radius,period=1009):
    """A3 cover of conservative redistribution between four contact channels.

    Every elementary action transfers one unit from one channel to another.
    All unordered pairs are used with both orientations by recurrent_orbit.
    The unbounded cover describes bulk inventory differences. Admissibility
    of these redistributions for an actual binary path is a separate question:
    a closed path also has equal numbers of 10 and 01 crossings.
    """
    return recurrent_orbit((period,)*len(CONTACT_TYPES),radius,contact_generators())


def contact_algebra():
    """Exact integer/rational certificates, including closure constraints."""
    import sympy as s
    conservation=s.ones(1,len(CONTACT_TYPES))
    primitive=s.Matrix([[1,0,0],[0,1,0],[0,0,1],[-1,-1,-1]])
    channels=s.Matrix([[1,0,1],[-1,0,1],[0,1,-1],[0,-1,-1]])
    quotient=s.Matrix([[1,0,0,-1],[0,1,0,-1],[0,0,1,-1]])
    closure=s.Matrix([[0,0,1,-1]])
    population=s.Matrix([[1,0,1,0]])
    roots=s.Matrix(contact_generators())
    ints=lambda matrix:[[int(v) for v in matrix.row(i)] for i in range(matrix.rows)]
    return dict(types=CONTACT_TYPES,conservation=[int(v) for v in conservation],
                free_rank=len(CONTACT_TYPES)-conservation.rank(),
                primitive_basis=ints(primitive),
                quotient_rank=quotient.rank(),quotient_kernel=[[int(x) for x in v] for v in quotient.nullspace()],
                conserved_image_index_in_diagonal_quotient=abs(int((quotient*primitive).det())),
                orthogonal_gram=ints(channels.T*channels),
                orthogonal_integer_index=abs(int(channels[:3,:].det())),
                root_covariance=ints(2*roots.T*roots),
                closed_path_rank=len(CONTACT_TYPES)-conservation.col_join(closure).rank(),
                fixed_population_closed_path_rank=len(CONTACT_TYPES)-conservation.col_join(closure).col_join(population).rank())


def contact_metric(domain):
    """Long-wave inverse metric derived from the actual conservative ports.

    First three inventory differences are primitive integer coordinates;
    the fourth is their negative sum. No Euclidean metric is supplied to L.
    """
    if len(domain.period_lengths)!=len(CONTACT_TYPES):
        raise ValueError('Expected the four-channel contact cover')
    roots=np.asarray(domain.generators,dtype=float)[:,:-1]
    return roots.T@roots


@dataclass
class ReturnDomain:
    adjacency: csr_matrix
    arrivals: np.ndarray
    source: int
    boundary: np.ndarray
    period_lengths: tuple[int,...]
    generators: tuple[tuple[int,...],...]
    phase_states: np.ndarray

    @property
    def interior(self):
        return np.flatnonzero(~self.boundary)

    def operators(self):
        inside=self.interior
        # Every missing outer continuation is grounded. Interior degrees are
        # counted from actual neighbors, never from an input dimension value.
        degree=np.asarray(self.adjacency.sum(axis=1)).ravel()[inside]
        A=self.adjacency[inside][:,inside]
        return degree,diags(degree)-A


def recurrent_orbit(period_lengths,radius,generators=None):
    """Explore the orbit of independent phase continuations up to a return cut.

    Internal addresses are phase residues. All measured radii are BFS arrival
    depths in the declared bidirectional continuation law. Each generator and
    its inverse is an elementary port here; the original successor executor
    does not by itself give the inverse action the same one-return latency.
    Coordinates are neither input nor available to the wave solver.
    """
    lengths=tuple(period_lengths)
    if not lengths or any(not isinstance(p,int) or p<1 for p in lengths):
        raise ValueError("Periods must have positive integer lengths")
    if generators is None:
        generators=tuple(tuple(int(i==j) for j in range(len(lengths))) for i in range(len(lengths)))
    generators=tuple(tuple(g) for g in generators)
    if not generators or any(len(g)!=len(lengths) or not any(g) for g in generators):
        raise ValueError("Each recurrent generator needs a nonzero phase action")
    reach=max(sum(abs(g[j]) for g in generators) for j in range(len(lengths)))
    if not lengths or radius<3 or any(p<=2*radius*reach+1 for p in lengths):
        raise ValueError("Need nonwrapping recurrent periods and a nontrivial observation cut")
    origin=(0,)*len(lengths)
    labels={origin:0}
    states=[origin]
    distance=[0]
    edges=set()
    pending=deque([0])
    while pending:
        i=pending.popleft()
        if distance[i]==radius: continue
        phase=states[i]
        for generator in generators:
            for direction in (-1,1):
                other=tuple((p+direction*g)%width for p,g,width in zip(phase,generator,lengths,strict=True))
                j=labels.get(other)
                if j is None:
                    j=len(states)
                    labels[other]=j
                    states.append(other)
                    distance.append(distance[i]+1)
                    pending.append(j)
                if i<j: edges.add((i,j))
    edges=np.array(sorted(edges),dtype=np.int32)
    n=len(states)
    row=np.r_[edges[:,0],edges[:,1]]
    col=np.r_[edges[:,1],edges[:,0]]
    A=csr_matrix((np.ones(len(row)),(row,col)),shape=(n,n))
    depths=np.array(distance)
    return ReturnDomain(A,depths,0,depths==radius,lengths,generators,np.array(states,dtype=np.int64))


def dimension_observation(domain):
    shells=np.bincount(domain.arrivals)
    # Integer finite differences detect the polynomial degree of actual shell
    # cardinalities. They do not alter the transport law or the organization.
    differences=shells[1:].astype(np.int64)
    degree=None
    for order in range(min(8,len(differences)-1)):
        if np.all(differences==differences[0]):
            degree=order
            break
        differences=np.diff(differences)
    return dict(shells=shells.tolist(),volumes=np.cumsum(shells).tolist(),
                polynomial_growth_dimension=None if degree is None else degree+1)


def discover_return_relations(domain,word_limit=6):
    """Query short equal continuations, then count unconstrained directions.

    This is a local-cover reconstruction for the commuting controls. The full
    finite return relations are intentionally outside this observation window.
    On an arbitrary presentation, missing longer relations can lower the rank.
    """
    import sympy as s
    generators=domain.generators
    def closes(word):
        state=[0]*len(domain.period_lengths)
        for exponent,generator in zip(word,generators,strict=True):
            direction=1 if exponent>0 else -1
            for _ in range(abs(exponent)):
                state=[(p+direction*g)%width for p,g,width in
                       zip(state,generator,domain.period_lengths,strict=True)]
        return not any(state)
    relations=[]
    for word in product(range(-word_limit,word_limit+1),repeat=len(generators)):
        size=sum(abs(n) for n in word)
        if 0<size<=word_limit and closes(word):
            # Keep one orientation of the relation, reducing report noise.
            if next(n for n in word if n)>0: relations.append(word)
    basis=[]
    rank=0
    for word in sorted(relations,key=lambda w:(sum(abs(n) for n in w),w)):
        candidate=s.Matrix(basis+[word]).rank()
        if candidate>rank:
            basis.append(word)
            rank=candidate
    return dict(word_limit=word_limit,independent_relation_words=basis,
                discovered_relation_rank=rank,local_free_rank=len(generators)-rank,
                scope="Commuting controls before full-period wrap; finite search is not a complete presentation solver")


def solve_delay(domain,mass_squared=0.0):
    if mass_squared<0: raise ValueError("A screening gap must be nonnegative")
    degree,L=domain.operators()
    source=np.zeros(len(degree))
    local_source=int(np.where(domain.interior==domain.source)[0][0])
    source[local_source]=1
    operator=L+diags(mass_squared*degree)
    field,code=cg(operator,source,rtol=1e-11,atol=1e-13,maxiter=4000)
    if code: raise RuntimeError(f"Return-response solve failed: {code}")
    residual=float(np.max(abs(operator@field-source)))
    full=np.zeros(len(domain.arrivals))
    full[domain.interior]=field
    return full,residual


def flux_observation(domain,field):
    upper=domain.adjacency.tocoo()
    chosen=upper.row<upper.col
    i,j=upper.row[chosen],upper.col[chosen]
    di,dj=domain.arrivals[i],domain.arrivals[j]
    records=[]
    for radius in range(int(np.max(domain.arrivals))):
        forward=(di<=radius)&(dj>radius)
        backward=(dj<=radius)&(di>radius)
        currents=np.r_[field[i[forward]]-field[j[forward]],field[j[backward]]-field[i[backward]]]
        records.append(dict(radius=radius,cut_midpoint=radius+.5,channels=len(currents),
                            total_flux=float(np.sum(currents)),mean_signed_gradient=float(np.mean(currents))))
    selected=records[max(2,len(records)//4):3*len(records)//4]
    exponent=float(-np.polyfit(np.log([r["cut_midpoint"] for r in selected]),
                              np.log([r["mean_signed_gradient"] for r in selected]),1)[0])
    return dict(cuts=records,measured_gradient_decay_exponent=exponent,
                max_flux_balance_error=max(abs(r["total_flux"]-1) for r in records))


def axis_response(domain,field):
    """Read a one-generator route after solving the coordinate-free operator.

    This is a directional control in the independent-generator presentation.
    Its phase address is a readout, not an input radial potential.
    """
    values={tuple(address):float(value) for address,value in zip(domain.phase_states,field,strict=True)}
    radius=int(np.max(domain.arrivals))
    profile=[]
    for depth in range(2,radius//2):
        at=lambda shift: values[(depth+shift,)+(0,)*(len(domain.period_lengths)-1)]
        profile.append(dict(return_depth=depth,delay=at(0),inward_gradient=(at(-1)-at(1))/2))
    # Stay beyond the lattice-scale core and well inside the observation cut.
    selected=[p for p in profile if radius//8<=p["return_depth"]<=radius//3]
    exponent=float(-np.polyfit(np.log([p["return_depth"] for p in selected]),
                              np.log([p["inward_gradient"] for p in selected]),1)[0])
    return dict(profile=profile,measured_axis_gradient_exponent=exponent,
                scope="Directional finite-domain control; isotropy is not inferred from this one route")


def propagate_return_wave(domain,steps,*,impulse=False,abel=None):
    """Exact finite dependency cone of a discrete two-slice return law.

    M(u_next-2u+u_prev)=-L u, M=degree. No damping, source-distance function,
    spatial coordinate or analytic radial profile enters the recurrence.
    """
    if abel is not None and not 0<abel<1: raise ValueError("Abel parameter must lie in (0,1)")
    if steps<1: raise ValueError("At least one completed propagation is required")
    M,L=domain.operators()
    distance=domain.arrivals[domain.interior]
    root=int(np.where(domain.interior==domain.source)[0][0])
    before=np.zeros(len(M))
    current=np.zeros(len(M))
    if not impulse: current[root]=before[root]=1
    first=np.full(len(M),-1,dtype=int)
    first[current!=0]=0
    outside_max=0.0
    energy=[]
    abel_sum=np.zeros(len(M))
    for time in range(steps+1):
        limit=time-1 if impulse else time
        outside=distance>limit
        outside_max=max(outside_max,float(np.max(abs(current[outside]),initial=0)))
        nonzero=(current!=0)&(first<0)
        first[nonzero]=time
        velocity=current-before
        energy.append(float(.5*np.dot(M*velocity,velocity)+.5*np.dot(current,L@before)))
        if abel is not None: abel_sum+=abel**time*current
        following=2*current-before-(L@current)/M
        if impulse and time==0: following[root]+=1/M[root]
        before,current=current,following
    start=1 if impulse else 0
    initial=energy[start]
    expected_time=distance+start
    expected=expected_time<=steps
    arrival_error=np.max(abs(first[expected]-expected_time[expected]))
    result=dict(outside_causal_cone_max=outside_max,first_arrival_error=int(arrival_error),
                reached=int(np.sum(first>=0)),expected_reached=int(np.sum(expected)),
                missing_arrivals=int(np.sum(expected&(first<0))),
                premature_arrivals=int(np.sum(~expected&(first>=0))),
                energy_relative_drift=float(np.max(abs(np.array(energy[start:])/initial-1))))
    if abel is not None:
        target,_=solve_delay(domain,(1-abel)**2/abel)
        result["abel_parameter"]=abel
        result["retarded_sum_resolvent_error"]=float(np.max(abs(abel_sum-target[domain.interior])))
    return result


def retained_front_trace(domain,work_per_return,external_steps):
    """A finite internal continuation rotates until its release port is reached.

    Changing the word's length changes the causal rate. It is state, not a
    diagnostic timer deciding whether an already reached event is performed.
    """
    if work_per_return<1: raise ValueError("A return needs at least one continuation")
    phase=deque([False]*(work_per_return-1)+[True])
    M,L=domain.operators()
    before=np.zeros(len(M))
    current=before.copy()
    current[0]=before[0]=1
    first=np.full(len(M),-1,dtype=int)
    first[0]=0
    for elapsed in range(1,external_steps+1):
        released=phase.popleft()
        phase.append(released)
        if released:
            following=2*current-before-(L@current)/M
            before,current=current,following
        selected=(first<0)&(current!=0)
        first[selected]=elapsed
    distance=domain.arrivals[domain.interior]
    selected=first>=0
    expected_time=work_per_return*distance
    expected=expected_time<=external_steps
    return dict(work_per_return=work_per_return,
                max_arrival_error=int(np.max(abs(first[expected]-expected_time[expected]))),
                missing_arrivals=int(np.sum(expected&(first<0))),
                premature_arrivals=int(np.sum(~expected&(first>=0))),
                observed_depth=int(np.max(distance[selected])))
