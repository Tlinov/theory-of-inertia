"""One shared return form, separate owned cuts, explicit remote obligations.

The literal IncidenceOrbit defines the transition law. This executor stores
its ordered encounter word and the reached cut instead of constructing every
two-swap encounter on every return. External references materialize only the
occurrences they touch; those objects retain their identity until receipt.
"""
from collections.abc import Sequence
from dataclasses import dataclass
from functools import lru_cache

from .incidence_returns import Encounter, incidence_roles


@dataclass(frozen=True)
class ReturnForm:
    encounters: tuple


@lru_cache(maxsize=1024)
def return_form(port, ports):
    """Compile orientations, without binding or identifying their owners."""
    return ReturnForm(tuple((i, role) for i, q in enumerate(ports)
                            for role in incidence_roles(port, q)))


@dataclass(frozen=True)
class CutAdvance:
    microsteps: int
    closed: bool
    blocked: bool
    private_spans: int


class EncounterView(Sequence):
    """Expand an owned occurrence only when another process reaches it."""
    def __init__(self, orbit, crossed):
        self.orbit, self.crossed = orbit, crossed

    def __len__(self):
        o = self.orbit
        return o._cut if self.crossed else len(o.form.encounters) - o._cut

    def __getitem__(self, index):
        if isinstance(index, slice):
            return tuple(self[i] for i in range(*index.indices(len(self))))
        if index < 0:
            index += len(self)
        if not 0 <= index < len(self):
            raise IndexError(index)
        absolute = index if self.crossed else self.orbit._cut + index
        return self.orbit._encounter(absolute, retain=True)


class CompiledIncidenceOrbit:
    def __init__(self, caller, port, word):
        self.caller, self.port = caller, port
        self.word = {}
        for q in word:
            if q.owner in self.word and self.word[q.owner] != q:
                raise ValueError('A retained owner cannot silently change orientation')
            self.word[q.owner] = q
        self._bindings = tuple(self.word.values())
        self.form = return_form(port, tuple(q.port for q in self._bindings))
        self._cut, self._half = 0, False
        self._objects = {}
        self._word_changed = False
        self.closed = not self.form.encounters
        self.pending = EncounterView(self, False)
        self.crossed = EncounterView(self, True)

    def _encounter(self, index, *, retain=False):
        if index in self._objects:
            return self._objects[index]
        binding, role = self.form.encounters[index]
        e = Encounter(self.caller, self._bindings[binding], role)
        e.returned = index < self._cut
        if index == self._cut and self._half:
            e.carrier, e.resident = e.resident, e.carrier
            e.outward = True
        if retain:
            self._objects[index] = e
        return e

    def attach(self, participant):
        if participant.owner in self.word:
            if self.word[participant.owner] != participant:
                raise ValueError('A retained owner cannot silently change orientation')
            return
        self.word[participant.owner] = participant
        self._word_changed = True
        self._bindings += (participant,)
        previous = len(self.form.encounters)
        # Retired bindings remain in this reached cut until its own closure.
        self.form = return_form(self.port, tuple(q.port for q in self._bindings))
        if len(self.form.encounters) > previous:
            self.closed = False

    def detach(self, owner):
        if owner not in self.word:
            return ()
        del self.word[owner]
        self._word_changed = True
        return tuple(self._encounter(i, retain=True)
                     for i in range(self._cut, len(self.form.encounters))
                     if self._bindings[self.form.encounters[i][0]].owner == owner
                     and not self._encounter(i).returned)

    def restart(self):
        if not self.closed:
            raise ValueError('Only a proved complete return permits a new orbit')
        if self._word_changed:
            bindings = tuple(self.word.values())
            if bindings != self._bindings:
                self._bindings = bindings
                self.form = return_form(self.port, tuple(q.port for q in bindings))
            self._word_changed = False
        self._objects.clear()
        self._cut, self._half = 0, False
        self.closed = not self.form.encounters

    def _drain_receipts(self):
        while self._cut < len(self.form.encounters):
            e = self._objects.get(self._cut)
            if e is None or not e.returned:
                break
            self._cut += 1
            self._half = False
        self.closed = self._cut == len(self.form.encounters)

    def advance(self):
        if self.closed:
            return None
        self._drain_receipts()
        if self.closed:
            return None
        e = self._encounter(self._cut)
        if e.external:
            return None
        event = e.advance()
        if e.returned:
            self._cut += 1
            self._half = False
        else:
            self._half = True
        self.closed = self._cut == len(self.form.encounters)
        return event

    def tick(self):
        """The same transition when the enclosing body needs only its return."""
        if self.closed:
            return False
        if self._objects:
            self._drain_receipts()
            if self.closed:
                return False
        e = self._objects.get(self._cut)
        if e is not None:
            if e.external:
                return False
            e.advance()
            self._half = e.outward
        else:
            self._half = not self._half
        if not self._half:
            self._cut += 1
        self.closed = self._cut == len(self.form.encounters)
        return True

    def closed_keys_since(self, cut):
        return tuple((self._bindings[binding].owner,role)
            for binding,role in self.form.encounters[cut:self._cut])

    def advance_cut(self, microsteps):
        """Advance private spans up to the next actual external obligation.

        A returned receipt consumes no private microstep. A materialized
        occurrence is advanced literally so outstanding references observe
        its exact state, including a departure after just the first swap.
        No full event log is generated: requesting it necessarily costs its
        output length and is provided by advance_many instead.
        """
        if microsteps < 0:
            raise ValueError('A batch has a nonnegative observation budget')
        consumed = spans = 0
        touched = sorted(i for i in self._objects if i >= self._cut)
        cursor = 0
        while consumed < microsteps and not self.closed:
            self._drain_receipts()
            if self.closed:
                break
            e = self._objects.get(self._cut)
            if e is not None:
                if e.external:
                    break
                self.advance()
                consumed += 1
                continue
            while cursor < len(touched) and touched[cursor] < self._cut:
                cursor += 1
            end = touched[cursor] if cursor < len(touched) else len(self.form.encounters)
            position = 2 * self._cut + int(self._half)
            take = min(microsteps - consumed, 2 * end - position)
            self._cut, half = divmod(position + take, 2)
            self._half = bool(half)
            consumed += take
            spans += 1
            self.closed = self._cut == len(self.form.encounters)
        blocked = bool(not self.closed and self._objects.get(self._cut)
                       and self._objects[self._cut].external
                       and not self._objects[self._cut].returned)
        return CutAdvance(consumed, self.closed, blocked, spans)

    def private_remaining(self):
        if self.closed:
            return 0
        pending = {i: e for i, e in self._objects.items() if i >= self._cut}
        if any(e.external and not e.returned for e in pending.values()):
            raise ValueError('This cut contains an undelivered external obligation')
        first = self._cut
        while first in pending and pending[first].returned:
            first += 1
        current = pending.get(first)
        half = current.outward if current is not None else (self._half if first == self._cut else False)
        work = 2 * (len(self.form.encounters) - self._cut
                    - sum(e.returned for e in pending.values())) - int(half)
        # A trailing receipt is drained by the next root call, even though
        # that call performs no private exchange. Its parent sees it then.
        last = pending.get(len(self.form.encounters) - 1)
        receipt_tick = bool(last is not None and last.returned)
        return work + int(receipt_tick)

    def advance_many(self, microsteps, *, folded=False):
        if microsteps < 0:
            raise ValueError('A batch has a nonnegative observation budget')
        events = []
        while microsteps and not self.closed:
            event = self.advance()
            if event is None:
                break
            events.append(event)
            microsteps -= 1
        return tuple(events)

    def reading(self):
        return dict(caller=self.caller, port=self.port,
            incidences=sum(len(incidence_roles(self.port, q.port)) for q in self.word.values()),
            crossed=tuple(self._encounter(i).key for i in range(self._cut)),
            pending=tuple(self._encounter(i).state()
                          for i in range(self._cut, len(self.form.encounters))),
            closed=self.closed)

    def state(self):
        return (self.caller, self.port, tuple(self.word.items()),
                tuple(self._encounter(i).state() for i in range(self._cut)),
                tuple(self._encounter(i).state()
                      for i in range(self._cut, len(self.form.encounters))), self.closed)
