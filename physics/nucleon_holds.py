"""Three-slot reduction of the author's BaryonSpinInertia and BaryonHoldEnergy laws.

A spin-down location spans the entire one-down, fixed-flavour sector. The
symmetric copies of the flavour word have equal contributions to each readout.
The charge, depth, spin projection and hold budget are computed independently
of the measurement file.
"""

from fractions import Fraction
from itertools import chain, combinations, permutations
from math import lcm
from physics.echo_impedance import UNIT, WORD, multiply
from physics.reciprocal_clocks import port_offers

Q = Fraction
UP_TREE = ((-1,), (1, 1, -1))
DOWN_TREE = ((1, -1, -1), (1,))
PAIR_CONTACTS = ((0, 1), (1, 2), (2, 0))


def transfer(velocity, held, impulse):
    after = velocity + impulse
    return after, held - velocity - after


def read_branch(tree, sense):
    """First unclosed child on a zero-velocity return of a two-tier word."""
    velocity = held = 0
    for outer, child in enumerate(tree):
        for inner, impulse in enumerate(child):
            velocity, held = transfer(velocity, held, impulse)
            if velocity == 0 and held:
                within = Q(inner+1, len(child))
                charge = sense * (outer+within) / len(tree)
                return charge, (sense*within) % 1, len(child)*within
    raise ValueError("the contact tree has no open return")


def cascade_holds(word, depth):
    velocity = held = first = service = second = 0
    for impulse in word:
        for _ in range(depth):
            before = velocity
            velocity, held = transfer(before, held, impulse)
            first += abs(velocity)
            service += abs(before)+abs(velocity)
            second += held
    assert (velocity, held) == (0, 0)
    return first, service, second


def spin_vector(minority):
    # Three cyclic placements minus the uniform (spin-3/2) component,
    # after choosing the reversed sheet at the odd flavour. Overall scale cancels.
    localized = [int(i == minority) for i in range(3)]
    return [len(localized)*a-sum(localized) for a in localized]


def spin_expectation(weights, amplitude):
    """Expectation of (sum s_i sigma_i)^2/4, using only exchanges of two slots."""
    norm = sum(a*a for a in amplitude)
    diagonal = 3*sum(s*s for s in weights)
    cross = 0
    for i, j in PAIR_CONTACTS:
        swapped = amplitude.copy()
        swapped[i], swapped[j] = swapped[j], swapped[i]
        overlap = sum(x*y for x,y in zip(amplitude, swapped))
        cross += weights[i]*weights[j]*(4*overlap-2*norm)
    return Q(diagonal*norm+cross, 4*norm)


def polarized_sum(weights, amplitude):
    norm = sum(a*a for a in amplitude)
    return sum(Q(a*a, norm)*(sum(weights)-2*weights[i]) for i,a in enumerate(amplitude))


def cyclic_spin_current(before, after):
    return sum(before[i]*after[j] - after[i]*before[j] for i,j in PAIR_CONTACTS)


def contact_orbit(shares):
    """First full return under one spin contact and one share handoff per event."""
    initial = (UNIT, WORD, shares)
    state = initial
    visited = set()
    while state not in visited:
        visited.add(state)
        frame, arms, held = state
        state = (multiply(frame, arms[0]), arms[1:]+arms[:1], held[1:]+held[:1])
    assert state == initial
    return len(visited)


class ReturningBranch:
    """Only an own handoff advances the local leaf and its retained current."""
    def __init__(self, tree, depth):
        if not tree or not all(tree):
            raise ValueError("each branch must have a nonempty contact word")
        self.tree, self.depth = tree, depth
        self.outer = self.inner = self.share = self.velocity = self.held = 0

    def state(self):
        return (self.outer,self.inner,self.share,self.velocity,self.held)

    def advance(self):
        child = self.tree[self.outer]
        self.velocity,self.held = transfer(self.velocity,self.held,child[self.inner])
        self.share = (self.share+1) % self.depth
        if self.share == 0:
            self.inner = (self.inner+1) % len(child)
            if self.inner == 0:
                self.outer = (self.outer+1) % len(self.tree)
                if self.outer == 0 and (self.velocity or self.held):
                    raise ValueError("the contact word leaves a secular current after one traversal")


def loaded_nucleon_return(slots, depth, service):
    """Read the rotor and then the whole rotor-plus-cascade at actual returns."""
    if not slots or depth < 1 or service not in ("independent","one_berth","all_pairs"):
        raise ValueError("invalid branch service")
    branches = [ReturningBranch(tree,depth) for tree in slots]
    rotor, arm, slot = UNIT, 0, 0
    own = offers = first_side = net_service = 0
    rotor_returns = []
    initial = (rotor,arm,slot,tuple(b.state() for b in branches))
    seen = set()
    while True:
        whole = (rotor,arm,slot,tuple(b.state() for b in branches))
        if whole in seen:
            if whole != initial:
                raise ValueError("this branch preparation has a transient")
            return {"period":offers, "own_handoffs":own, "rotor_homes":rotor_returns,
                    "first_service_orientation":first_side, "net_service":net_service}
        seen.add(whole)
        branch = branches[slot]
        work = 0
        if service == "one_berth":
            work = int(branch.held != 0)
        elif service == "all_pairs":
            work = abs(branch.held)
        for half,side in enumerate(port_offers(work, -1 if branch.held < 0 else 1)):
            offers += 1
            if side:
                net_service += side
                if half % 2 == 0:
                    first_side += side
            else:
                branch.advance()
                rotor = multiply(rotor,WORD[arm])
                arm = (arm+1) % len(WORD)
                slot = (slot+1) % len(slots)
                own += 1
                if rotor==UNIT and arm==slot==0:
                    rotor_returns.append(offers)


def shared_baryon_experiment(depth, single_period):
    output = {}
    for service in ("independent","one_berth","all_pairs"):
        p = loaded_nucleon_return((UP_TREE,UP_TREE,DOWN_TREE),depth,service)
        n = loaded_nucleon_return((DOWN_TREE,DOWN_TREE,UP_TREE),depth,service)
        assert p["period"] == n["period"] and p["rotor_homes"] == n["rotor_homes"]
        assert p["first_service_orientation"] == -n["first_service_orientation"]
        assert p["net_service"] == n["net_service"] == 0
        output[service] = {"p":p, "n":n, "Te_Tp_full":Q(single_period,p["period"]),
                           "Te_Tn_full":Q(single_period,n["period"]),
                           "Te_Tp_first_rotor":Q(single_period,p["rotor_homes"][0])}
    return output


def nucleon_experiment():
    branches = [read_branch(UP_TREE, 1), read_branch(DOWN_TREE, -1)]
    word = tuple(chain.from_iterable(UP_TREE))
    count = len(PAIR_CONTACTS)
    depth = lcm(2*len(word), count)
    assert depth == len(word)*len(set(permutations(range(count))))
    held = cascade_holds(word, depth)
    boundary = len(word)*depth
    channel = sum(held)
    single = [channel + 3*depth*s*s + boundary*q*q for q, _, s in branches]
    results = {}
    for name, slots in (("p", (0,0,1)), ("n", (1,1,0))):
        q, residues, open_leaves = zip(*(branches[i] for i in slots))
        # A nonempty proper subset of these shares cannot close its own debt.
        assert sum(residues) % 1 == 0 and all(
            sum(part) % 1 for k in (1, 2) for part in combinations(residues, k))
        amp = spin_vector(2)
        currents = (cyclic_spin_current(amp, amp[-1:]+amp[:-1]),
                    cyclic_spin_current(amp, amp[1:]+amp[:1]))
        assert currents[0] == -currents[1]
        spin = spin_expectation(open_leaves, amp)
        ticks = len(slots)*channel + boundary*(spin+sum(q)**2)
        moments = [charge/single[i] for i, charge in zip(slots, q)]
        results[name] = dict(ticks=ticks, mass=ticks/boundary, charge=sum(q),
                             spin_hold=spin, cyclic_spin_currents=currents,
                             tree_moment=polarized_sum(q,amp),
                             moment_per_tick=polarized_sum(moments,amp))
    p, n = results["p"], results["n"]
    for entry in results.values():
        entry["g"] = 2*p["ticks"]*entry.pop("moment_per_tick")
    periods = tuple(contact_orbit(slots) for slots in ((0,), (0,0,1), (1,1,0)))
    return {"depth": depth, "period": boundary, "cascade": held, "branches": branches,
            "live_port_feedback":shared_baryon_experiment(depth,periods[0]),
            "bare_contact_periods_e_p_n": periods, "bare_Te_Tp": Q(periods[0],periods[1]),
            "bare_Te_Tn": Q(periods[0],periods[2]),
            "p": p, "n": n, "splitting": n["mass"]-p["mass"],
            "equal_inertia_ratio": p["tree_moment"]/n["tree_moment"],
            "unequal_inertia_ratio": p["g"]/n["g"]}
