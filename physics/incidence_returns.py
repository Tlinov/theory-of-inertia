"""Owned endpoint encounters and their persistent return cuts.

An incidence is a required mutual encounter, not a delay counter. Its two
microsteps exchange the caller and the reached resident and return them.
A cut remembers each unfinished encounter even when its owner leaves.
"""
from collections import deque
from copy import deepcopy
from dataclasses import dataclass, field


@dataclass(frozen=True)
class Participation:
    owner: object
    port: tuple
    continuation: object = None


def incidence_roles(p, q):
    a, b = p
    c, d = q
    if a == b or c == d or any(x not in range(4) for x in (a,b,c,d)):
        raise ValueError('A directed participation has two distinct contact ends')
    # Same-side agreement shares a return. Crossed ends add a return.
    return tuple(role for role, required in (
        ('give-unshared', a != c), ('receive-unshared', b != d),
        ('give-crossed', a == d), ('receive-crossed', b == c)) if required)


@dataclass
class Encounter:
    caller: object
    reached: Participation
    role: str
    carrier: object = None
    resident: object = None
    outward: bool = False
    returned: bool = False
    external: bool = False

    def __post_init__(self):
        self.carrier = (self.caller, 'continuing')
        self.resident = (self.reached.owner, self.caller, self.role)

    @property
    def key(self):
        return self.reached.owner, self.role

    def advance(self):
        if self.returned:
            raise ValueError('An already returned encounter cannot act twice')
        before = self.carrier, self.resident
        self.carrier, self.resident = self.resident, self.carrier
        if self.outward:
            self.outward = False
            self.returned = True
            assert self.carrier == (self.caller, 'continuing')
            assert self.resident == (self.reached.owner, self.caller, self.role)
        else:
            self.outward = True
        return (self.key, before, (self.carrier, self.resident), self.returned)

    def state(self):
        return (self.key, self.carrier, self.resident, self.outward, self.returned, self.external)


@dataclass
class ReturnDebt:
    """The released owner takes these actual reached encounters with it.

    The caller keeps suspended claims. The travelling endpoint has its own
    state; it cannot update the caller until a receipt has actually arrived.
    """
    owner: object
    encounters: tuple
    issuer: object = None
    dispatched: bool = False
    acknowledged: bool = False
    pending: deque = field(init=False)
    trace: list = field(default_factory=list)

    def __post_init__(self):
        self.pending = deque(deepcopy(e) for e in self.encounters if not e.returned)
        for encounter in self.encounters:
            encounter.external = True

    @property
    def complete(self):
        return not self.pending

    def advance(self):
        if not self.pending:
            raise ValueError('No outstanding return travels with this owner')
        encounter = self.pending[0]
        event = encounter.advance()
        self.trace.append((encounter.caller,event))
        if encounter.returned:
            self.pending.popleft()
        return event

    def acknowledge(self):
        if not self.complete or self.acknowledged:
            raise ValueError('Only one delivered complete return may close a remote debt')
        for e in self.encounters:
            e.carrier=(e.caller,'continuing')
            e.resident=(e.reached.owner,e.caller,e.role)
            e.outward=False
            e.returned=True
        self.acknowledged=True

    def state(self):
        return (self.owner,tuple(e.state() for e in self.encounters),
                tuple(e.state() for e in self.pending),self.dispatched,self.acknowledged)


class IncidenceOrbit:
    def __init__(self, caller, port, word):
        self.caller, self.port = caller, port
        self.word = {}
        self.pending = deque()
        self.crossed = []
        self.closed = False
        for participant in word:
            self.attach(participant)
        if not self.pending:
            self.closed = True

    def attach(self, participant):
        if participant.owner in self.word:
            if self.word[participant.owner] != participant:
                raise ValueError('A retained owner cannot silently change orientation')
            return
        self.word[participant.owner] = participant
        fresh = [Encounter(self.caller, participant, role)
                 for role in incidence_roles(self.port, participant.port)]
        if fresh:
            self.pending.extend(fresh)
            self.closed = False

    def detach(self, owner):
        if owner not in self.word:
            return ()
        del self.word[owner]
        # Keep the whole old cut. Unreturned debts now travel with their owner.
        return tuple(e for e in self.pending if e.reached.owner == owner and not e.returned)

    def restart(self):
        if not self.closed:
            raise ValueError('Only a proved complete return permits a new orbit')
        self.pending = deque(Encounter(self.caller, q, role) for q in self.word.values()
                             for role in incidence_roles(self.port, q.port))
        self.crossed.clear()
        self.closed = not self.pending

    def closed_keys_since(self, cut):
        """Actual occurrences newly moved across the owned return cut."""
        return tuple(e.key for e in self.crossed[cut:])

    def advance(self):
        if self.closed:
            return None
        # A remote receipt closes its original occurrence, in original order.
        while self.pending and self.pending[0].returned:
            self.crossed.append(self.pending.popleft())
        if not self.pending:
            self.closed = True
            return None
        encounter = self.pending[0]
        if encounter.external:
            return None
        event = encounter.advance()
        if encounter.returned:
            self.crossed.append(self.pending.popleft())
        self.closed = not self.pending
        return event

    def advance_many(self, microsteps, *, folded=False):
        """Private batch; callers must split it at every external encounter.

        Folding removes only the two swaps of a still-private complete
        encounter. A one-swap suffix is executed and retained explicitly.
        """
        if microsteps < 0:
            raise ValueError('A batch has a nonnegative observation budget')
        events = []
        while microsteps and not self.closed:
            if self.pending and self.pending[0].external and not self.pending[0].returned:
                break
            if (folded and microsteps >= 2 and self.pending and
                    not self.pending[0].outward and not self.pending[0].returned):
                e = self.pending.popleft()
                initial = e.carrier, e.resident
                # exchange(exchange(state)) = state, with both cuts reported.
                events.extend(((e.key, initial, initial[::-1], False),
                               (e.key, initial[::-1], initial, True)))
                e.returned = True
                self.crossed.append(e)
                self.closed = not self.pending
                microsteps -= 2
            else:
                event = self.advance()
                if event is not None:
                    events.append(event)
                    microsteps -= 1
                elif not self.closed:
                    break
        return tuple(events)

    def tick(self):
        return self.advance() is not None

    def reading(self):
        return dict(caller=self.caller, port=self.port,
            incidences=sum(len(incidence_roles(self.port,q.port)) for q in self.word.values()),
            crossed=tuple(e.key for e in self.crossed),
            pending=tuple(e.state() for e in self.pending), closed=self.closed)

    def state(self):
        return (self.caller, self.port, tuple(self.word.items()),
                tuple(e.state() for e in self.crossed), tuple(e.state() for e in self.pending), self.closed)
