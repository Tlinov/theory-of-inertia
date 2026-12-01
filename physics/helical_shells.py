"""Exact scattering of equal incident port shares on the signed cover of shell words.

Addresses are reduced words in the three commuting transport channels. The carried
frame uses the noncommuting product for the same contacts. Each first-arrival
reference is written by a real shortest path in a specified preparation order.
"""

from collections import Counter, deque
from fractions import Fraction
from itertools import permutations

from physics.echo_impedance import FRAME, ROTOR, SIGNED_PORTS, UNIT, multiply

MINUS = multiply(ROTOR, ROTOR)
TRIAD = (ROTOR, FRAME, multiply(ROTOR, FRAME))
ORIGIN = ()


def reverse(port):
    return multiply(MINUS, port)


def extend(address, port):
    """Cancel the opposite contact or insert a letter into the commuting word."""
    letters = list(address)
    opposite = reverse(port)
    if opposite in letters:
        letters.remove(opposite)
    else:
        letters.append(port)
        letters.sort()
    return tuple(letters)


def frontiers(radius, triad, initial):
    order = [p for axis in triad for p in (axis, reverse(axis))]
    references = {ORIGIN: initial}
    pending = deque([ORIGIN])
    while pending:
        source = pending.popleft()
        if len(source) > radius:
            continue
        for port in order:
            target = extend(source, port)
            if target not in references:
                references[target] = multiply(references[source], port)
                pending.append(target)
    return references


def precession_word(axis, transverse):
    """Turn the arriving transverse arm by the axial generator until it returns."""
    if axis[1:] == transverse[1:]:
        raise ValueError("the arms of a transverse circuit must be distinct")
    word = [transverse]
    hand = multiply(axis, transverse)
    while hand != transverse:
        word.append(hand)
        hand = multiply(axis, hand)
    return tuple(word)


def traverse(frame, circuit):
    for hand in circuit:
        frame = multiply(frame, hand)
    return frame


def exact_balances(rows, costs):
    """Solve the integer balance system by fraction-free elimination.

    An inward offer succeeds in at most two successive attempts on the same
    port. Every state therefore has a finite path to absorption. The transient matrix
    is therefore invertible and its principal minors are positive. All right
    hand sides share it. Substitution below checks the original integer rows.
    """
    size = len(rows)
    width = len(costs[0])
    matrix = []
    for i, destinations in enumerate(rows):
        line = [0]*size
        line[i] = len(SIGNED_PORTS)
        for j, count in destinations.items():
            line[j] -= count
        matrix.append(line + costs[i])
    previous = 1
    for k in range(size-1):
        pivot = matrix[k][k]
        assert pivot > 0
        for i in range(k+1, size):
            row, above = matrix[i], matrix[k]
            left = row[k]
            for j in range(k+1, size+width):
                numerator = pivot*row[j] - left*above[j]
                row[j], remainder = divmod(numerator, previous)
                assert remainder == 0
            row[k] = 0
        previous = pivot
    values = [[Fraction(0)]*width for _ in rows]
    for i in reversed(range(size)):
        row = matrix[i]
        for c in range(width):
            rhs = row[size+c] - sum(row[j]*values[j][c] for j in range(i+1, size) if row[j])
            values[i][c] = Fraction(rhs, row[i])
    for i, successors in enumerate(rows):
        for c in range(width):
            assert len(SIGNED_PORTS)*values[i][c] == costs[i][c] + sum(
                multiplicity*values[j][c] for j, multiplicity in successors.items())
    return values


def helical_scattering(radius, mode, triad=TRIAD, initial=UNIT):
    if radius < 1 or mode not in ("open", "reserve", "reoffer", "both_faces"):
        raise ValueError("positive depth and a known contact rule required")
    refs = frontiers(radius, triad, initial)
    states = [(word, frame) for word, reference in refs.items() if 0 < len(word) <= radius
              for frame in (reference, reverse(reference))]
    index = {state: i for i, state in enumerate(states)}
    circuits = {p: precession_word(p, next(arm for arm in triad if arm[1:] != p[1:]))
                for p in SIGNED_PORTS}
    rows, costs = [], []
    for word, frame in states:
        destinations = Counter()
        exits = contacts = 0
        for port in SIGNED_PORTS:
            target = extend(word, port)
            carried = frame
            if mode == "both_faces" or (len(target) > len(word) and mode != "open"):
                carried = traverse(carried, circuits[port])
                contacts += len(circuits[port])
                if multiply(carried, port) != refs[target]:
                    if mode in ("reoffer", "both_faces"):
                        # The missed port loses its turn. The changed sheet
                        # competes at this address with all six ports again.
                        destinations[index[word, carried]] += 1
                        continue
                    carried = traverse(carried, circuits[port])
                    contacts += len(circuits[port])
                assert multiply(carried, port) == refs[target]
            if len(target) > radius:
                exits += 1
            elif target:
                destinations[index[target, multiply(carried, port)]] += 1
        rows.append(destinations)
        costs.append([exits, len(SIGNED_PORTS), contacts])
    values = exact_balances(rows, costs)
    launches = [index[extend(ORIGIN, p), multiply(initial, p)] for p in SIGNED_PORTS]
    escape, offers, transverse_contacts = [
        sum(values[i][col] for i in launches)/len(launches) for col in range(3)]
    assert 0 < escape <= 1
    return dict(escape=escape, launches_per_escape=1/escape,
                offers_per_launch=offers, transverse_contacts_per_launch=transverse_contacts)


def helical_experiment():
    # The arm used to start the closed transverse word cannot tune its holonomy.
    for axis in SIGNED_PORTS:
        for transverse in SIGNED_PORTS:
            if transverse[1:] != axis[1:]:
                circuit = precession_word(axis, transverse)
                address = ORIGIN
                for port in circuit:
                    address = extend(address, port)
                assert address == ORIGIN and traverse(UNIT, circuit) == MINUS
    samples = {}
    for radius in (1, 2, 3):
        at_depth = {mode: helical_scattering(radius, mode)
                    for mode in ("open", "reserve", "reoffer", "both_faces")}
        assert at_depth["reserve"]["escape"] == at_depth["open"]["escape"]
        assert at_depth["reoffer"]["escape"] < at_depth["open"]["escape"]
        samples[radius] = at_depth
    # All six preparation orders and a shifted origin of the carried frame.
    for triad in permutations(TRIAD):
        assert helical_scattering(2, "reoffer", triad, FRAME) == samples[2]["reoffer"]
    return samples
