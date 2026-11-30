"""Tagged, closed contact words and the open continuations they retain."""
from collections import deque
from dataclasses import dataclass, field

from .contact_motion import contact_ports
from .return_weave import RadialWeave


RETURN_WORD = ((0, 3), (0, 3), (0, 1), (1, 2),
               (0, 4), (0, 4), (1, 2), (0, 1))


@dataclass(frozen=True)
class OpenReturn:
    port: tuple
    origin: object
    participant: object = None
    debts: tuple = ()
    transfer_returns: tuple = ()


@dataclass
class ContactCycle:
    residents: list
    word: deque = field(default_factory=lambda: deque(RETURN_WORD))
    seam: tuple = RETURN_WORD
    waiting: deque = field(default_factory=deque)

    @classmethod
    def make(cls, name, core=0, phase=0):
        cycle = cls([(name, core, i, side) for i, side in enumerate((1, 0, 0, 1, 0))])
        for _ in range(phase % len(RETURN_WORD)):
            a, b = cycle.word.popleft()
            cycle.residents[a], cycle.residents[b] = cycle.residents[b], cycle.residents[a]
            cycle.word.append((a, b))
        # A clock returns to its own chosen cut, including a nonzero phase cut.
        cycle.seam = tuple(cycle.word)
        return cycle

    def hold(self, continuation):
        # Two literal exchanges restore all five identities before the parent.
        self.waiting.extend(((0, 3, continuation), (0, 3, continuation)))

    def advance(self, folded=False):
        if self.waiting:
            if folded and len(self.waiting) >= 2 and self.waiting[0] == self.waiting[1]:
                self.waiting.popleft()
                self.waiting.popleft()
                return False, 2
            a, b, _ = self.waiting.popleft()
            self.residents[a], self.residents[b] = self.residents[b], self.residents[a]
            return False, 1
        a, b = self.word.popleft()
        self.residents[a], self.residents[b] = self.residents[b], self.residents[a]
        self.word.append((a, b))
        return tuple(self.word) == self.seam, 1

    def signature(self):
        copy = self.residents[:]
        result = []
        for a, b in self.word:
            result.append((copy[a][-1], copy[b][-1]))
            copy[a], copy[b] = copy[b], copy[a]
        assert copy == self.residents
        return tuple(result)

    def state(self):
        return (tuple(self.residents), tuple(self.word), tuple(self.waiting), self.seam)


class BoundCycle:
    """A retained form with its own tagged participants and shared phase."""
    def __init__(self, form, binding):
        self.form, self.binding = form, binding

    @property
    def residents(self):
        return [(name, self.binding, role, side) for name, _, role, side in self.form.residents]

    @property
    def word(self):
        return self.form.word

    @property
    def waiting(self):
        return self.form.waiting

    def signature(self):
        return self.form.signature()

    def state(self):
        return (tuple(self.residents), tuple(self.word), tuple(self.waiting), self.form.seam)


class CycleFamily:
    def __init__(self, name, count, phase):
        self.form = ContactCycle.make(name, 0, phase)
        self.count = count

    def __len__(self):
        return self.count

    def __getitem__(self, index):
        if not 0 <= index < self.count:
            raise IndexError(index)
        return BoundCycle(self.form, index)


@dataclass
class Body:
    name: str
    cores: list
    motion_gate: dict
    open_steps: deque = field(default_factory=deque)
    pending_steps: deque = field(default_factory=deque)
    probes: dict = field(default_factory=dict)
    emission_ports: deque = field(default_factory=deque)
    emission_seam: object = None
    gate_seam: object = None
    heading: object = None
    parent: object = None
    half_seam: tuple = ()
    encounters: deque = field(default_factory=deque)
    radial: object = None

    @classmethod
    def make(cls, name, cores=1, phase=0, folded=False):
        if cores < 1:
            raise ValueError('A body needs at least one retained child')
        children = CycleFamily(name,cores,phase) if folded else [ContactCycle.make(name, k, phase) for k in range(cores)]
        ports = deque((a, b) for a in range(4) for b in range(4) if a != b)
        gates = {port: deque((name, half, k) for half in (0,1) for k in range(cores)) for port in ports}
        word=tuple(children[0].word)
        halfway=len(word)//2
        return cls(name, children, gates, emission_ports=ports, emission_seam=ports[0],
                   gate_seam=(name,0,0),half_seam=word[halfway:]+word[:halfway])

    def hold(self, continuation):
        if isinstance(self.cores,CycleFamily):
            self.cores.form.hold(continuation)
            return
        for cycle in self.cores:
            cycle.hold(continuation)

    def advance(self):
        if self.radial is not None and self.radial.returning is not None:
            return 'return' if self.radial.continue_return() else None
        intrinsic=not self.cores[0].waiting
        if isinstance(self.cores,CycleFamily):
            closed=self.cores.form.advance()[0]
        else:
            flags = [cycle.advance()[0] for cycle in self.cores]
            assert len(set(flags)) == 1
            closed=flags[0]
        if closed:
            if self.radial is not None and self.radial.begin_return():
                return None
            return 'return'
        if intrinsic and tuple(self.cores[0].word)==self.half_seam:return 'half'
        return None

    def retain(self, port, origin=None, participant=None):
        inverse = (port[1], port[0])
        credit = OpenReturn(port,origin,participant)
        previous = next((item for item in self.open_steps if item.port == inverse),None)
        if previous is not None:
            self.open_steps.remove(previous)
            return (previous, credit)
        self.open_steps.append(credit)
        return ()

    def enable_radial_return(self, rings=('11', '00')):
        if self.radial is not None:
            raise ValueError('An existing radial return keeps its participants')
        self.radial = RadialWeave(rings)

    def retained_ports(self):
        # The internal word visits the four contact types in its own order.
        # Its closed sequence telescopes to zero open four-channel charge.
        ports = [port for core in self.cores for port in contact_ports(core.signature())]
        ports.extend(c.port for c in self.open_steps)
        if self.radial is not None:
            ports.extend(c.port for c in self.radial.inventory())
        return tuple(ports)

    def retention_reading(self):
        from .spatial_energy import spatial_reading
        result = spatial_reading(self.retained_ports())
        result['word_direction_per_return'] = result.pop('velocity')
        result['open_momentum'] = spatial_reading(c.port for c in self.open_steps)['momentum']
        result['radial_participants'] = (len(self.radial.inventory()) if self.radial is not None else 0)
        result['rings'] = tuple(self.radial.rings) if self.radial is not None else ()
        return result

    def transport_half(self):
        if not self.open_steps or self.parent is not None:
            return None
        # Each half visits the next owned child participation. Both halves
        # of all children must return before an external handover is released.
        # Several contributions can leave several pending local handovers;
        # none can skip a contact or a receiving period's return.
        for credit in self.open_steps:
            port=credit.port
            self.heading = port
            gate = self.motion_gate[port]
            gate.rotate(-1)
            if gate[0] == self.gate_seam:
                self.pending_steps.append(port)
        return self.pending_steps.popleft() if self.pending_steps else None

    def identity(self):
        return tuple(sorted(r[:3] for cycle in self.cores for r in cycle.residents))

    def state(self):
        return (self.name, tuple(c.state() for c in self.cores), tuple((p,tuple(g)) for p,g in self.motion_gate.items()),
                tuple(self.open_steps), tuple(self.pending_steps), self.heading, self.parent,
                self.half_seam,tuple(self.encounters),self.radial.state() if self.radial is not None else None)


def isolated_returns(body, count, *, folded=False):
    """Fold only complete private words with no waiting or external encounter.

    This helper does not bypass a causal port receipt in the live network.
    A fold there is legal only after the same dependency boundary is reached.
    """
    if count < 0 or any(c.waiting for c in body.cores) or (body.radial is not None and
            (body.radial.busy or body.radial.returning is not None)):
        raise ValueError('Only an unencumbered full return can be folded')
    before = body.state()
    retained = len(body.radial.held) if body.radial is not None else 0
    if not folded:
        for _ in range(count * (len(RETURN_WORD) + retained)):
            body.advance()
    assert body.state() == before
    contacts=count*(8*len(body.cores)+retained)
    return dict(returns=count, literal_contacts=contacts,
                executed_contacts=0 if folded else contacts, state=before)
