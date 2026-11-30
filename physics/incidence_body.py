"""Clock and transfer permission obtained from the same named return orbits."""
from dataclasses import dataclass, replace
from collections import Counter

from .contact_motion import CONTACTS
from .incidence_returns import Participation, IncidenceOrbit, ReturnDebt
from .compiled_incidence import CompiledIncidenceOrbit
from .period_body import Body, CycleFamily, OpenReturn


@dataclass(frozen=True)
class TransferReturn:
    owner: object
    port: tuple
    returned_cut: tuple


def owned_contact_word(name, index, core):
    residents=list(core.residents)
    trace=[]
    for a,b in core.word:
        contact=CONTACTS.index(str(residents[a][-1])+str(residents[b][-1]))
        trace.append((contact,(a,b),(residents[a][:3],residents[b][:3])))
        residents[a],residents[b]=residents[b],residents[a]
    assert residents==core.residents
    crossings=[(first,second) for first,second in zip(trace,trace[1:]+trace[:1]) if first[0]!=second[0]]
    return tuple(Participation((name,'word',index,i),(a[0],b[0]),(a,b))
                 for i,(a,b) in enumerate(crossings))


class IncidenceBody(Body):
    @classmethod
    def make(cls, *args, **kwargs):
        body = super().make(*args, **kwargs)
        body.motion_gate = {}  # The fixed child-count control lives in Body.
        body.orbit_type = CompiledIncidenceOrbit if isinstance(body.cores,CycleFamily) else IncidenceOrbit
        body.base_word = tuple(q for k,core in enumerate(body.cores)
                               for q in owned_contact_word(body.name,k,core))
        body.held_orbits = {q.owner:body.orbit_type(q.owner,q.port,body.base_word) for q in body.base_word}
        body.open_orbits = {}
        body.bound_steps = []
        body.known_word = {q.owner:q for q in body.base_word}
        body.departing = {}
        body.transport_waiting = {}
        body.departing_transfers = {}
        body.core_returned = False
        body.last_microcontacts = 0
        body.last_closed_encounters = ()
        # Readouts below have no role in permitting a transition.
        body.orbit_passages = {}
        body.orbit_closures = {}
        body.closed_ports = Counter()
        return body

    def owned_word(self):
        credits = [*self.bound_steps, *self.open_steps]
        if self.radial is not None:
            credits.extend(self.radial.inventory())
        return self.base_word + tuple(Participation(c.participant,c.port,c.origin) for c in credits)

    def synchronize(self):
        word = self.owned_word()
        current = {q.owner:q for q in word}
        if len(current) != len(word) or None in current:
            raise ValueError('Every retained occurrence has one distinct named owner')
        active = {c.participant for c in self.open_steps}
        orbits = self.held_orbits | self.open_orbits
        for owner in tuple(k for k in self.known_word if k not in current):
            debts = []
            for orbit in orbits.values():
                debts.extend(orbit.detach(owner))
            departing = orbits.pop(owner, None)
            self.held_orbits.pop(owner,None)
            self.open_orbits.pop(owner,None)
            grant=self.transport_waiting.pop(owner,None)
            if grant is not None:
                self.departing_transfers[owner]=grant
                if grant in self.pending_steps:self.pending_steps.remove(grant)
            if departing is not None:
                debts.extend(e for e in departing.pending if not e.returned)
            # An encounter may belong both to the caller's and resident's cut.
            unique = tuple({id(e):e for e in debts if not e.external}.values())
            if unique:
                self.departing[owner] = ReturnDebt(owner,unique,self.name)
        for q in word:
            if q.owner not in self.known_word:
                for orbit in orbits.values():
                    orbit.attach(q)
                orbit = self.orbit_type(q.owner,q.port,word)
                orbits[q.owner] = orbit
                self.held_orbits[q.owner] = orbit
            elif self.known_word[q.owner] != q:
                raise ValueError('An acquired continuation changed without an encounter')
        # Radial release changes the role of the same unfinished orbit.
        for owner,orbit in orbits.items():
            if owner in active:
                self.held_orbits.pop(owner,None)
                self.open_orbits[owner] = orbit
            else:
                self.open_orbits.pop(owner,None)
                self.held_orbits[owner] = orbit
        for owner,grant in tuple(self.transport_waiting.items()):
            if not self.open_orbits[owner].closed:
                # A new owner reached the body before the outward handover.
                # Its incidences extend the same cut; the old permit waits.
                if grant not in self.pending_steps:
                    raise AssertionError('An in-flight body cannot acquire a local participant')
                self.pending_steps.remove(grant)
                del self.transport_waiting[owner]
        self.known_word = current

    def accept_radial_release(self, credits):
        """Opposed owners returned by one enclosing ring share a closed seam.

        Bind their actual orbits inside the body; unmatched owners continue
        outward. The binding rule is part of this executable construction.
        It is stronger than preserving the four contact labels alone.
        """
        pending = list(credits)
        unbound = []
        while pending:
            first = pending.pop(0)
            partner = next((c for c in pending if c.port==first.port[::-1]),None)
            if partner is None:
                unbound.append(first)
            else:
                pending.remove(partner)
                self.bound_steps.extend((first,partner))
        # All emitted owners must keep a home before synchronize removes any.
        for credit in unbound:
            self.open_steps.append(credit)
        self.synchronize()
        cancelled = []
        for credit in unbound:
            if credit not in self.open_steps:
                continue
            partner = next((c for c in self.open_steps if c is not credit and c.port==credit.port[::-1]),None)
            if partner is not None:
                self.open_steps.remove(credit);self.open_steps.remove(partner)
                cancelled.extend((partner,credit))
        self.synchronize()
        return tuple(self.take_departing(c) for c in cancelled)

    def retain(self, port, origin=None, participant=None):
        cancelled = super().retain(port,origin,participant)
        self.synchronize()
        return tuple(self.take_departing(c) for c in cancelled)

    def release_bound(self):
        if self.core_returned or tuple(self.cores[0].word)!=self.cores[0].seam or any(
                o.crossed or any(e.outward for e in o.pending) for o in self.held_orbits.values()):
            raise ValueError('Disassembly needs the actual complete return cut')
        released=tuple(self.bound_steps)
        self.bound_steps.clear()
        self.synchronize()
        return tuple(self.take_departing(c) for c in released)

    def take_departing(self, credit):
        self.synchronize()
        debt = self.departing.pop(credit.participant,None)
        grant=self.departing_transfers.pop(credit.participant,None)
        return replace(credit,debts=credit.debts+((debt,) if debt is not None else ()),
                       transfer_returns=credit.transfer_returns+((grant,) if grant is not None else ()))

    def advance(self, *, expose_closed_encounters=False):
        self.synchronize()
        self.last_microcontacts = 0
        closed_encounters = []
        self.last_closed_encounters = ()
        half = False
        if not self.core_returned:
            intrinsic = not self.cores[0].waiting
            if isinstance(self.cores,CycleFamily):
                self.core_returned = self.cores.form.advance()[0]
            else:
                flags = [c.advance()[0] for c in self.cores]
                assert len(set(flags)) == 1
                self.core_returned = flags[0]
            self.last_microcontacts += len(self.cores)
            half = intrinsic and not self.core_returned and tuple(self.cores[0].word)==self.half_seam
        for owner,orbit in self.held_orbits.items():
            before = len(orbit.crossed) if expose_closed_encounters else None
            if orbit.tick():
                self.last_microcontacts += 1
            if expose_closed_encounters:
                closed_encounters.extend((owner,key) for key in orbit.closed_keys_since(before))
        self.last_closed_encounters = tuple(closed_encounters)
        for owner,orbit in self.open_orbits.items():
            if owner in self.transport_waiting:continue
            progressed = orbit.tick()
            if progressed:
                self.last_microcontacts += 1
                self.orbit_passages[owner] = self.orbit_passages.get(owner,0)+1
            if orbit.closed:
                if not orbit.word or not orbit.reading()['incidences']:
                    raise ValueError('A freely shared word needs a separate free-signal continuation')
                grant=TransferReturn(owner,orbit.port,tuple(e.key for e in orbit.crossed))
                self.pending_steps.append(grant)
                self.transport_waiting[owner]=grant
        if self.core_returned and all(o.closed for o in self.held_orbits.values()):
            for orbit in self.held_orbits.values():
                orbit.restart()
            self.core_returned = False
            return 'return'
        return 'half' if half else None

    def complete_transport(self, grant):
        if self.transport_waiting.get(grant.owner)!=grant:
            raise ValueError('A handover must return its own outstanding transport claim')
        orbit=self.open_orbits[grant.owner]
        if not orbit.closed:raise ValueError('An unfinished internal orbit cannot relocate')
        del self.transport_waiting[grant.owner]
        self.orbit_closures[grant.owner]=self.orbit_closures.get(grant.owner,0)+1
        self.closed_ports[grant.port]+=1
        orbit.restart()

    def advance_private(self, microsteps):
        from .private_incidence import advance_private
        return advance_private(self, microsteps)

    def transport_half(self):
        # A host half/tick never rotates a gate; only returned encounters do.
        return self.pending_steps.popleft() if self.pending_steps and self.parent is None else None

    def retained_ports(self):
        return tuple(q.port for q in self.owned_word())

    def clock_cut(self):
        """Read the literal cut of every owned clock orbit; no state is advanced."""
        return tuple((owner,2*len(o.crossed)+int(bool(o.pending) and o.pending[0].outward))
                     for owner,o in self.held_orbits.items())

    def orbit_reading(self):
        return dict(held=[o.reading() for o in self.held_orbits.values()],
                    directed=[dict(o.reading(),microsteps=self.orbit_passages.get(owner,0),
                        transfers=self.orbit_closures.get(owner,0)) for owner,o in self.open_orbits.items()])

    def state(self):
        return (super().state(),tuple(self.bound_steps), tuple((k,o.state()) for k,o in self.held_orbits.items()),
                tuple((k,o.state()) for k,o in self.open_orbits.items()),self.core_returned,
                tuple((k,d.state()) for k,d in self.departing.items()),
                tuple(self.transport_waiting.items()),tuple(self.departing_transfers.items()))


def private_returns(body, count, *, folded=False):
    """Fold complete autonomous returns after checking the reached seam.

    The caller supplies a sealed private interval. Live messages are never
    moved across it; a body with an open encounter or transfer is rejected.
    """
    if count < 1 or body.open_steps or body.pending_steps or body.encounters or body.departing or (
            body.radial is not None and (body.radial.busy or body.radial.returning is not None)):
        raise ValueError('A private return excludes every pending external encounter')
    if any(c.waiting for c in body.cores) or any(
            (o._cut or o._half or o.private_remaining() != 2*len(o.form.encounters))
            if isinstance(o,CompiledIncidenceOrbit) else
            (o.crossed or any(e.outward or e.external or e.reached.owner not in o.word for e in o.pending))
            for o in body.held_orbits.values()):
        raise ValueError('An unresolved or changing cut cannot be folded')
    before=body.state()
    if folded and all(isinstance(o,CompiledIncidenceOrbit) for o in body.held_orbits.values()):
        from .private_incidence import private_period
        depth=private_period(body)
        result=body.advance_private(depth*count)
        if body.state()!=before:
            raise AssertionError('Compiled return changed its complete owned state')
        return dict(returns=count,return_depth=depth,literal_contacts=result.microcontacts,
                    evaluated_contacts=len(body.cores[0].word),identical_complete_state=True,
                    cost_scope='source prefix contacts; form preparation and state decoding are separate',
                    reused_returns=result.reused_returns,compiled_from_words=True)
    # One literal orbit certifies this complete state and its actual period.
    contacts=0;depth=0
    while True:
        event=body.advance();depth+=1;contacts+=body.last_microcontacts
        if event=='return':break
    if body.state()!=before:
        raise ValueError('This cut is not a complete own return')
    if not folded:
        for _ in range(count-1):
            for _ in range(depth):body.advance()
        assert body.state()==before
    return dict(returns=count,return_depth=depth,literal_contacts=contacts*count,
                evaluated_contacts=contacts if folded else contacts*count,
                identical_complete_state=body.state()==before)
