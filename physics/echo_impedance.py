"""Equal service of signed ports on each shell of the three-channel echo graph.

The radial projection identifies all the addresses of a shell. This is a
specified transport law. The cardinality of a shell alone does not impose it.
"""

from fractions import Fraction
from itertools import product
from math import comb, gcd

Q = Fraction
UNIT = (0, 0, 0)
ROTOR = (0, 1, 0)
FRAME = (0, 0, 1)


def multiply(x, y):
    """Signed product in the existing basis (-1)^s i^a j^b."""
    s, a, b = x
    t, c, d = y
    return s ^ t ^ (a & c) ^ (b & d) ^ (b & c), a ^ c, b ^ d


SIGNED_PORTS = tuple(x for x in product(range(2), repeat=3) if x[1:] != (0, 0))
WORD = (ROTOR, FRAME)


def rotated_port(frame, port):
    inverse = multiply(multiply(frame, frame), frame)
    return multiply(multiply(frame, port), inverse)


def lifted_returns(shares):
    """Refine each contact into local shares and measure the first two closures."""
    if shares < 1:
        raise ValueError("a contact must have a positive width")
    state, cursor, local, elapsed = UNIT, 0, 0, 0
    projected = None
    while True:
        elapsed += 1
        local += 1
        if local != shares:
            continue
        local = 0
        state = multiply(state, WORD[cursor])
        cursor = (cursor + 1) % len(WORD)
        if cursor == 0 and state[1:] == (0, 0):
            if projected is None:
                projected = elapsed
            if state == UNIT:
                return projected, elapsed


def shell_classes(radius):
    """Classify reduced unsigned-length words by occupied independent channels."""
    if radius < 0:
        raise ValueError("negative radius")
    if radius == 0:
        return [(0, 1)]
    channels = len(SIGNED_PORTS) // 2
    return [(k, comb(channels, k) * 2**k * comb(radius-1, k-1))
            for k in range(1, min(radius, channels)+1)]


def cut_ports(radius):
    # At a site with k occupied axes, exactly k of its six steps go inward.
    return sum(count * (len(SIGNED_PORTS)-k) for k, count in shell_classes(radius))


def shell_feedback(radius):
    """Return fraction at a shell before absorption at the open outer boundary.

    The inner return h satisfies (B+F) h = B + F * outer_return * h.
    A full inward handoff counts as one return, an outward trip may restart it.
    """
    if radius < 1:
        raise ValueError("at least one scattering shell is required")
    returned = Q(0)
    for r in range(radius, 0, -1):
        inward, outward = cut_ports(r-1), cut_ports(r)
        returned = inward / (inward + outward * (1-returned))
    return 1 / (1-returned)


def impedance_bounds(radius):
    z = shell_feedback(radius)
    # E0/Ej = 1/(D+1), D=2j(j+1). The tail of 1/D telescopes.
    j = radius + 1
    d = 2*j*(j+1)
    tail = Q(1, 2*j)
    return z + tail*Q(d, d+1), z + tail


def radial_ports(radius):
    ports = []
    for r in range(1, radius+1):
        back, out = cut_ports(r-1), cut_ports(r)
        common = gcd(back, out)
        ports.append((back//common, (back+out)//common))
    return ports


def returns_from_shells(ports, heads, revolutions=None):
    """Run one admitted pulse up to its physical return or its outer exit."""
    r = 1
    while 1 <= r <= len(ports):
        back, total = ports[r-1]
        slot = heads[r-1]
        heads[r-1] = (slot+1) % total
        if revolutions is not None and heads[r-1] == 0:
            revolutions[r-1] += 1
        r += -1 if slot < back else 1
    return r == 0


def pulse_cycle(radius, origin=0, refinement=1):
    """Count complete excursions event by event; no rate formula is used here.

    A gyro contact advances its alternating word on emission. A return composes
    the incoming signed channel with the gyro, changing its next orientation.
    In local coordinates this is right multiplication by the emitted axis and
    is reversible. An escape leaves only the emission step. The mixed shell erases
    its label on admission; permuting six entrance labels leaves counts equal.
    Count a full return of the entire device from its first recurrent state.
    An initial vector of shell phases may have a finite transient.
    """
    if radius < 1 or refinement < 1:
        raise ValueError("shell count and contact width must be positive")
    ports = radial_ports(radius)
    offsets = (origin,)*radius if isinstance(origin,int) else tuple(origin)
    if len(offsets) != radius:
        raise ValueError("one initial phase is needed for each shell")
    heads = [offset % total for offset, (_,total) in zip(offsets,ports)]
    state, cursor, local, outlet = UNIT, 0, 0, 0
    emitted = escaped = returned = 0
    previous_counts = {}
    while True:
        whole = (state,cursor,local,outlet,tuple(heads))
        if whole in previous_counts:
            transient, earlier_returns, earlier_escapes = previous_counts[whole]
            sent, hits, escapes = emitted-transient, returned-earlier_returns, escaped-earlier_escapes
            assert sent == hits+escapes and escapes > 0
            return transient, sent, hits, escapes
        previous_counts[whole] = (emitted,returned,escaped)
        local = (local+1) % refinement
        if local == 0:
            state = multiply(state, WORD[cursor])
            cursor = (cursor+1) % len(WORD)
        entrance = rotated_port(state, SIGNED_PORTS[outlet])
        outlet = (outlet+1) % len(SIGNED_PORTS)
        emitted += 1
        if returns_from_shells(ports, heads):
            returned += 1
            state = multiply(entrance, state)
        else:
            escaped += 1


def radial_experiment():
    for state in product(range(2), repeat=3):
        assert {rotated_port(state, p) for p in SIGNED_PORTS} == set(SIGNED_PORTS)
    for r in range(1, 33):
        assert sum(count for _, count in shell_classes(r)) == 4*r*r+2
        assert cut_ports(r) == 6*(2*r*r+2*r+1)
    pulses = []
    for r in range(1, 4):
        for origin in (0, 1, 2):
            transient, sent, returned, escaped = pulse_cycle(r, origin)
            assert Q(sent, escaped) == shell_feedback(r)
            pulses.append((r, origin, transient, sent, returned, escaped))
    # Independent phase origins for both shells, including transient states.
    transient_lengths = {}
    for phases in product(*(range(total) for _,total in radial_ports(2))):
        transient, sent, _, escaped = pulse_cycle(2,phases)
        assert Q(sent,escaped) == shell_feedback(2)
        transient_lengths[transient] = transient_lengths.get(transient,0)+1
    depth = 16  # numerical truncation only; both infinite-tail bounds are reported
    z = shell_feedback(depth)
    assert z == sum(Q(cut_ports(0), cut_ports(j)) for j in range(depth+1))
    lo, hi = impedance_bounds(depth)
    # Enclose the infinite object independently of the depth-16 display.
    fine_lo, fine_hi = impedance_bounds(512)
    billion = 10**9
    limit_billionths = ((fine_lo*billion)//1, -((-fine_hi*billion)//1))
    assert 1 < lo < hi < Q(3, 2)
    lifts = [(k, *lifted_returns(k)) for k in range(1, 9)]
    assert all(outer == 4*k and inner == 2*outer for k, outer, inner in lifts)
    coupled = [(k, *pulse_cycle(2, refinement=k)) for k in range(1, 9)]
    assert all(Q(sent, escaped) == shell_feedback(2) for _,_,sent,_,escaped in coupled)
    return {"shells": depth, "finite": z, "infinite_bounds": (lo, hi),
            "depth_512_limit_billionths":limit_billionths,
            "pulse_counts_radius_origin_transient_sent_returned_escaped": pulses,
            "two_shell_independent_starts_by_transient": transient_lengths,
            "refinement_quotient_full": lifts, "coupled_refinements": coupled}
