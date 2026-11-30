"""History at a return port, with separate encounter, sheet and release events."""
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import lcm

from physics.echo_impedance import (SIGNED_PORTS, UNIT, WORD, multiply, radial_ports,
                                    returns_from_shells, rotated_port, shell_feedback)


@dataclass(frozen=True)
class ContactTrace:
    side: int
    difference: Fraction

    @classmethod
    def encounter(cls, rotor_phase, contact_phase, standing_side):
        return cls(standing_side, (contact_phase-rotor_phase) % 1)

    def matches(self, rotor_phase, phase, arrival_side):
        return self.side == arrival_side and self.difference == (phase-rotor_phase) % 1


class LocalHolding:
    """Unit shares of a co-oriented nested period. Each child home advances its parent."""
    def __init__(self, radices):
        if not radices or min(radices) < 1:
            raise ValueError("the holding needs positive local periods")
        self.radices = radices
        self.phase = [0]*len(radices)
        self.shares = [[] for _ in radices]
        self.frame = UNIT

    def meet(self, resident, incoming):
        if resident == incoming:
            return (resident, incoming)
        self.shares[0].extend((resident,incoming))
        return ()

    def traverse(self, arm):
        self.frame = multiply(self.frame, arm)

    def child_home(self):
        for i, radix in enumerate(self.radices):
            self.phase[i] = (self.phase[i]+1) % radix
            if self.phase[i]:
                return ()
            ready, self.shares[i] = self.shares[i], []
            if i+1 == len(self.phase):
                return tuple(ready)
            self.shares[i+1].extend(ready)
        raise AssertionError("unreachable holding level")


def eligible(memory, rotor_phase, live_phases, side):
    # Return all candidates. Their names are used only for delivery.
    return frozenset(name for name, trace in memory.items()
                     if trace.matches(rotor_phase, live_phases[name], side))


def inverse(arm):
    return multiply(multiply(arm,arm),arm)


def locked_contact_cycle(radius, retain_sheet, reverse_service=False, basis=UNIT):
    """Each port remembers the relative frame of its first actual encounter.

    The holder offers a unit at each rotor step. A refused unit stays with
    the holder. A returning admitted unit acts back on the emitting frame.
    Input offers and actual launches across the shell boundary are counted
    separately over the first complete recurrent cycle of all the machinery.
    """
    if radius < 1:
        raise ValueError("the contact must face at least one shell")
    shells = radial_ports(radius)
    heads = [0]*radius
    revolutions = [0]*radius
    order = SIGNED_PORTS[::-1] if reverse_service else SIGNED_PORTS
    ports = tuple(rotated_port(basis,port) for port in order)
    address = {port:k for k,port in enumerate(ports)}
    arms = tuple(rotated_port(basis,arm) for arm in WORD)
    local_frames = [UNIT]*len(ports)
    remembered = [None]*len(ports)
    rotor, cursor, outlet = UNIT, 0, 0
    previous_counts = {}
    offers = launches = escapes = rotor_homes = 0
    while True:
        whole = (rotor,cursor,outlet,tuple(local_frames),tuple(remembered),tuple(heads))
        if whole in previous_counts:
            transient, earlier_launches, earlier_escapes, old_homes, old_revs = previous_counts[whole]
            trials = offers-transient
            entered = launches-earlier_launches
            exits = escapes-earlier_escapes
            homes = rotor_homes-old_homes
            turns = tuple(now-old for now,old in zip(revolutions,old_revs))
            return {"transient":transient, "offers":trials, "launched":entered,
                    "escaped":exits, "retained":trials-entered, "returned":entered-exits,
                    "shell_revolutions":turns, "rotor_homes":homes,
                    "mean_escape_period_over_rotor_period":Fraction(homes,exits) if exits and homes else None,
                    "offers_per_escape":Fraction(trials,exits) if exits else None,
                    "launched_per_escape":Fraction(entered,exits) if exits else None}
        previous_counts[whole] = (offers,launches,escapes,rotor_homes,tuple(revolutions))
        offers += 1
        rotor = multiply(rotor,arms[cursor])
        cursor = (cursor+1) % len(arms)
        contact = rotated_port(rotor,ports[outlet])
        outlet = (outlet+1) % len(ports)
        k = address[contact]
        difference = multiply(inverse(rotor),local_frames[k])
        observed = difference if retain_sheet else difference[1:]
        local_frames[k] = multiply(local_frames[k],contact)
        if remembered[k] is None:
            remembered[k] = observed
        if observed == remembered[k]:
            launches += 1
            if returns_from_shells(shells,heads,revolutions):
                rotor = multiply(contact,rotor)
            else:
                escapes += 1
        if rotor == UNIT and cursor == 0:
            rotor_homes += 1


def phase_lock_experiment():
    cases = []
    for radius in (1,2):
        for signed in (False,True):
            for reverse in (False,True):
                reading = locked_contact_cycle(radius,signed,reverse)
                assert reading["launched_per_escape"] == shell_feedback(radius)
                if radius == 2:
                    u,v = reading["shell_revolutions"]
                    assert reading["launched"]+5*v == 6*u and 5*u == 18*v
                    assert reading["escaped"] == 13*v
                assert reading == locked_contact_cycle(radius,signed,reverse,basis=WORD[0])
                cases.append({"shells":radius, "retains_sheet":signed,
                              "reversed_service":reverse, **reading})
    return cases


def return_packet(path):
    store = LocalHolding((2,2))
    assert store.meet(1,1) == (1,1) and not any(store.shares)
    assert store.meet(1,-1) == ()
    frames, inventories = [], []
    for arm in path:
        store.traverse(arm)
        frames.append(store.frame)
        released = store.child_home()
        inventories.append(tuple(map(len,store.shares)))
        assert len(released)+sum(inventories[-1]) == 2
    assert released == (1,-1)
    return frames[-1], inventories


def contact_experiment():
    paths = []
    for a,b in product(SIGNED_PORTS, repeat=2):
        if multiply(a,b) == multiply(b,a):
            continue
        tree, stores = return_packet((a,b,inverse(b),inverse(a)))
        square, again = return_packet((a,b,inverse(a),inverse(b)))
        assert tree == UNIT and square == (1,0,0) and stores == again
        # Both signed paths have the same inventory of arms. The receiving
        # contact must have met this relative phase and side before.
        memory = {name: ContactTrace.encounter(0,0,side)
                  for name,side in (("left",0),("right",1))}
        now = {"left":0,"right":0}
        assert eligible(memory,0,now,tree[0]) == {"left"}
        assert eligible(memory,0,now,square[0]) == {"right"}
        paths.append((tree[0],square[0]))
    assert len(paths) == 24

    counts = {}
    for period in (2,3):
        tally = [0,0,0]
        for old_l,old_r,new_l,new_r in product(range(period), repeat=4):
            old = {"L": Fraction(old_l,period), "R": Fraction(old_r,period)}
            present = {"L": Fraction(new_l,period), "R": Fraction(new_r,period)}
            traces = {n: ContactTrace.encounter(0,x,0) for n,x in old.items()}
            hit = eligible(traces,0,present,0)
            tally[len(hit)] += 1
            shift = Fraction(1,period)
            rotated = {n:(p+shift)%1 for n,p in present.items()}
            assert eligible(traces,shift,rotated,0) == hit
            assert eligible(dict(reversed(traces.items())),0,present,0) == hit
        counts[period] = tally

    # Each offer is the holder's own release event. Edge phases advance by the
    # measured relative rates; the lcm sets only the length of the observation.
    contacts = {"back": 2, "out": 3}
    phases = dict.fromkeys(contacts,Fraction(0))
    traces = {c: ContactTrace.encounter(0,p,0) for c,p in phases.items()}
    cycle = []
    for _ in range(lcm(*contacts.values())):
        for c, period in contacts.items():
            phases[c] = (phases[c]+Fraction(1,period))%1
        cycle.append(sorted(eligible(traces,0,phases,0)))
    assert not any(phases.values())
    return {"arm_pairs":len(paths),"sheet_backtrack_commutator":paths[0],
            "held_by_level_after_each_child_home":stores, "zero_one_two_matches":counts,
            "offers_on_2_3_local_returns":cycle, "closed_gate_cycles":phase_lock_experiment()}
