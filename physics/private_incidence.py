"""Exact continuation of a sealed interval of an actual IncidenceBody.

The source contact word and all held return words run concurrently. Each
waits at its own seam; the body restarts them only after the last return.
All arithmetic below comes from those words, including incomplete cuts.
The caller must keep external processes outside this explicitly private
interval. This module does not predict a remote message's arrival.
"""
from dataclasses import dataclass

from .compiled_incidence import CompiledIncidenceOrbit
from .period_body import CycleFamily


@dataclass(frozen=True)
class EventRun:
    kind: str
    first: int
    stride: int
    count: int


@dataclass(frozen=True)
class PrivateAdvance:
    steps: int
    microcontacts: int
    complete_returns: int
    reused_returns: int
    events: tuple


def _source_plan(body):
    core = body.cores.form if isinstance(body.cores, CycleFamily) else body.cores[0]
    word = tuple(core.word)
    order = list(range(len(core.residents)))
    for a, b in word:
        order[a], order[b] = order[b], order[a]
    if order != list(range(len(order))):
        raise ValueError('The source word does not return every named resident')
    if body.core_returned:
        return 0, None
    for n in range(1, len(word) + 1):
        if word[n:] + word[:n] == core.seam:
            remaining = n
            break
    else:
        raise ValueError('The source seam is outside the actual cyclic word')
    half = next((n for n in range(1, remaining)
                 if word[n:] + word[:n] == body.half_seam), None)
    return remaining, half


def _validate(body, *, allow_open=False):
    if tuple(body.known_word.values()) != body.owned_word():
        raise ValueError('The body must synchronize its reached owners before private continuation')
    if ((body.open_steps and not allow_open) or body.pending_steps or body.encounters or body.departing
            or body.transport_waiting or body.departing_transfers or body.parent is not None
            or (body.radial is not None and (body.radial.busy or body.radial.returning is not None))
            or any(c.waiting for c in body.cores)):
        raise ValueError('A private interval has no external encounter or transfer in progress')
    if not all(isinstance(o, CompiledIncidenceOrbit) for o in body.held_orbits.values()):
        raise ValueError('Private continuation requires compiled owned cuts')
    remaining = [o.private_remaining() for o in body.held_orbits.values()]
    core_remaining, half = _source_plan(body)
    return core_remaining, half, remaining


def _prefix(body, count, core_remaining, orbit_remaining):
    cores = [body.cores.form] if isinstance(body.cores, CycleFamily) else body.cores
    take = min(count, core_remaining)
    for core in cores:
        # At most the source word length, independent of the forecast horizon.
        order = list(range(len(core.residents)))
        for a, b in tuple(core.word)[:take]:
            order[a], order[b] = order[b], order[a]
        core.residents[:] = [core.residents[i] for i in order]
        core.word.rotate(-take)
    body.core_returned = take == core_remaining
    contacts = take * len(body.cores)
    last_contacts = len(body.cores) * (count <= core_remaining)
    for orbit, remaining in zip(body.held_orbits.values(), orbit_remaining):
        last_receipt = orbit._objects.get(len(orbit.form.encounters)-1)
        empty_last = bool(last_receipt is not None and last_receipt.returned)
        contacts += orbit.advance_cut(count).microsteps
        last_contacts += count <= remaining - int(empty_last)
    body.last_microcontacts = last_contacts
    closed = body.core_returned and all(o.closed for o in body.held_orbits.values())
    if closed:
        for orbit in body.held_orbits.values():
            orbit.restart()
        body.core_returned = False
    return contacts, closed


def private_period(body):
    core, _, orbits = _validate(body)
    if body.core_returned or core != len(body.cores[0].word) or any(
            o._cut or o._half for o in body.held_orbits.values()):
        raise ValueError('A complete period starts at the body return seam')
    return max(core, *orbits)


def next_private_event(body):
    """First enclosing-body event obtained from its reached component words."""
    core, half, orbits = _validate(body)
    closed = max(core, *orbits)
    return min(closed, half) if half is not None else closed


def next_causal_event(body):
    """A directed continuation may advance until its own transfer permission.

    Its open direction is retained in the word. The first completed open
    orbit is a boundary, since the following root action may move the body.
    """
    core, half, held = _validate(body, allow_open=True)
    opened = [o.private_remaining() for o in body.open_orbits.values()]
    bounds = [max(core, *held), *opened]
    if half is not None:
        bounds.append(half)
    return min(bounds)


def advance_before_event(body, steps):
    """Exact prefix of an interacting body's law, before its next event."""
    if steps < 0 or steps >= next_causal_event(body):
        raise ValueError('This continuation reaches an enclosing or transfer event')
    core, _, held = _validate(body, allow_open=True)
    if steps == 0:
        return 0
    contacts, closed = _prefix(body, steps, core, held)
    if closed:
        raise AssertionError('The private prefix crossed an enclosing return')
    for owner, orbit in body.open_orbits.items():
        result = orbit.advance_cut(steps)
        if result.microsteps != steps or result.closed or result.blocked:
            raise AssertionError('A directed cut crossed its causal boundary')
        body.orbit_passages[owner] = body.orbit_passages.get(owner, 0) + steps
        contacts += steps
        body.last_microcontacts += 1
    return contacts


def advance_private(body, steps):
    if steps < 0:
        raise ValueError('A continuation has a nonnegative step budget')
    core, half, orbits = _validate(body)
    if steps == 0:
        return PrivateAdvance(0, 0, 0, 0, ())
    events = []
    first_return = max(core, *orbits)
    if first_return == 0:
        raise ValueError('A body must contain an actual nonempty return word')
    prefix = min(steps, first_return)
    contacts, closed = _prefix(body, prefix, core, orbits)
    if half is not None and half <= prefix:
        events.append(EventRun('half', half, 0, 1))
    if not closed:
        return PrivateAdvance(steps, contacts, 0, 0, tuple(events))
    core, half, orbits = _validate(body)
    period = max(core, *orbits)
    cycles, tail = divmod(steps - prefix, period)
    # Every component is now at its own seam, with all named owners returned.
    # Complete future words reproduce this same state without being sampled.
    contacts += cycles * (core * len(body.cores) + sum(orbits))
    events.append(EventRun('return', prefix, period, cycles + 1))
    if cycles and half is not None:
        events.append(EventRun('half', prefix + half, period, cycles))
    if cycles:
        body.last_microcontacts = (len(body.cores) * (period <= core)
                                   + sum(period <= n for n in orbits))
    if tail:
        added, closed = _prefix(body, tail, core, orbits)
        assert not closed
        contacts += added
        if half is not None and half <= tail:
            events.append(EventRun('half', prefix + cycles * period + half, 0, 1))
    return PrivateAdvance(steps, contacts, cycles + 1, cycles, tuple(events))
