"""Oriented handover and owned child returns.

An initial network supplies two owned continuation permutations, not a period
length or a list of future contacts. A completed displacement leaves a return
claim at that participation. Claims close only by their actual owners coming
back. A displaced composite must finish its own open return before its caller
can leave the reached participation.

This is a candidate realization of the relational principle. The two-sided
continuation rule and finite initial network are explicit assumptions.
"""
from dataclasses import dataclass


@dataclass(frozen=True)
class Atom:
    identity: str
    side: int

    def __post_init__(self):
        if self.side not in (0, 1):
            raise ValueError('A reached side is binary')


@dataclass
class Contact:
    resident: object
    continuations: tuple


@dataclass(frozen=True)
class ReturnClaim:
    participation: str
    resident: str


@dataclass(frozen=True)
class OpenReturn:
    participant: str
    reached: str
    side: int


@dataclass(frozen=True)
class Departure:
    participation: str
    participant: str
    continuations: tuple


@dataclass(frozen=True)
class Exchange:
    owner: str
    participation: str
    arrived: str
    displaced: str
    incoming_side: int
    outgoing_side: int
    following: str | None
    awaits: str | None

    @property
    def contact(self):
        return f'{self.incoming_side}{self.outgoing_side}'


@dataclass(frozen=True)
class Returned:
    owner: str
    boundary_participant: str
    reached: str
    participants: tuple
    first_formation: bool
    side: int
    full_participation: bool


@dataclass(frozen=True)
class Resumed:
    owner: str
    returned_child: str
    participation: str
    following: str


def handover(incoming, contact):
    """The shared primitive: arrival stays, the actual resident continues."""
    displaced = contact.resident
    sides = incoming.side, displaced.side
    contact.resident = incoming
    return displaced, sides


def returned_continuation(held, carrier, returned):
    if (held is None or returned.owner != held.participant or
            carrier.identity != held.participant):
        raise ValueError('A foreign return cannot resume this departure')
    return held.continuations[returned.side]


class ActivePeriod:
    """A finite open organization becomes retained by its executed return.

The object initially owns parts and continuations. ``formed`` records a
completed return; it does not enable or choose any physical transition.
There are no duration, speed, return counters, or prescribed mutual partners.
"""
    def __init__(self, identity, carrier, contacts, reached):
        self.identity, self.carrier = identity, carrier
        self.contacts = dict(contacts)
        self.reached = reached
        self.departure = None
        self.origin = None
        self.claims = {}
        self.unreturned = set()
        self.formed = False
        self.validate()

    @property
    def side(self):
        # The other face of an actually open return is exposed until its
        # participant and required participations return. This reads an owned
        # relation, never a timer or an externally assigned phase angle.
        return self.carrier.side if self.origin is None else 1-self.origin.side

    @property
    def closed(self):
        return self.origin is None and self.departure is None

    def members(self):
        return (self.carrier, *(c.resident for c in self.contacts.values()))

    def inventory(self):
        return tuple(sorted(leaf for member in self.members()
                            for leaf in (member.inventory() if isinstance(member, ActivePeriod)
                                         else ((member.identity, member.side),))))

    def validate(self, owned=None):
        # Every whole and every constituent has one owner in this organization.
        # The shared registry also rejects cycles before descending into them.
        owned = set() if owned is None else owned
        if self.identity in owned:
            raise ValueError('A participant cannot have two owners or contain itself')
        owned.add(self.identity)
        sites = set(self.contacts)
        if not sites or self.reached not in sites:
            raise ValueError('An open continuation must reach an owned participation')
        for side in (0, 1):
            if any(len(c.continuations)!=2 for c in self.contacts.values()):
                raise ValueError('A participation has two oriented continuations')
            if sorted(c.continuations[side] for c in self.contacts.values()) != sorted(sites):
                raise ValueError('Each side preserves one incoming and outgoing continuation per participation')
        members = self.members()
        if len({m.identity for m in members}) != len(members):
            raise ValueError('A participation cannot duplicate an owned member')
        if self.departure is not None:
            if not isinstance(self.carrier, ActivePeriod) or self.carrier.identity != self.departure.participant:
                raise ValueError('A held departure belongs to its actual displaced child')
        for member in members:
            if isinstance(member, ActivePeriod):
                member.validate(owned)
            elif isinstance(member, Atom):
                if member.identity in owned:
                    raise ValueError('A constituent cannot belong to two periods')
                owned.add(member.identity)
            else:
                raise ValueError('A participation holds an atom or an actual period')

    def physical(self):
        """Readout only; no transition uses this whole-state representation."""
        def read(member):
            return (member.identity, member.physical()) if isinstance(member, ActivePeriod) else member
        return (read(self.carrier), self.reached,
                tuple((site, read(c.resident), tuple(c.continuations)) for site,c in sorted(self.contacts.items())),
                self.departure, self.origin, tuple(sorted(self.claims.items())), tuple(sorted(self.unreturned)))

    def _open(self):
        self.origin = OpenReturn(self.carrier.identity, self.reached, self.carrier.side)
        self.claims = {}
        self.unreturned = set()

    def _complete(self):
        if (self.departure is not None or self.unreturned or
                self.origin is None or (self.carrier.identity, self.reached) !=
                (self.origin.participant,self.origin.reached)):
            return ()
        complete = set(self.claims)==set(self.contacts)
        event = Returned(self.identity, self.carrier.identity, self.reached,
                         tuple(claim.resident for claim in self.claims.values()), complete and not self.formed,
                         self.carrier.side, complete)
        self.origin = None
        self.claims = {}
        self.formed = self.formed or complete
        return (event,)

    def _resume(self, returned):
        held = self.departure
        self.reached = returned_continuation(held, self.carrier, returned)
        self.departure = None
        return (Resumed(self.identity, returned.owner, held.participation, self.reached), *self._complete())

    def step(self):
        """Execute one reached contact, including its causal return cascade."""
        if self.departure is not None:
            events = self.carrier.step()
            own_return = next((e for e in events if isinstance(e, Returned)
                               and e.owner == self.carrier.identity), None)
            return events + (self._resume(own_return) if own_return is not None else ())
        if self.origin is None:
            self._open()
        site = self.reached
        contact = self.contacts[site]
        incoming, displaced = self.carrier, contact.resident
        if site not in self.claims:
            self.claims[site] = ReturnClaim(site, displaced.identity)
        self.carrier, (incoming_side, outgoing_side) = handover(incoming, contact)
        if incoming.identity == self.claims[site].resident:
            self.unreturned.discard(site)
        else:
            self.unreturned.add(site)
        following = contact.continuations[outgoing_side]
        child = displaced.identity if isinstance(displaced, ActivePeriod) else None
        event = Exchange(self.identity, site, incoming.identity, displaced.identity,
                         incoming_side, outgoing_side, following if child is None else None, child)
        if child is not None:
            # The attained participation retains BOTH real continuations. The
            # child's actual returned side selects its departure, not a phase
            # predicted before that return has happened.
            self.departure = Departure(site, child, tuple(contact.continuations))
            return (event,)
        self.reached = following
        return (event, *self._complete())


def open_period(identity, sides, continuations, *, reached=0):
    """Prepare finite open relations. No return length is provided or computed."""
    names = tuple(f'{identity}/{i}' for i in range(len(sides)-1))
    members = [Atom(f'{identity}:{i}', side) for i, side in enumerate(sides)]
    return ActivePeriod(identity, members[0],
        {site: Contact(members[i+1], tuple(names[continuations[s][i]] for s in (0,1)))
         for i, site in enumerate(names)}, names[reached])


def encounter(identity, arriving, resident):
    """Prepare one actual shared participation, without declaring it periodic.

Its first owned return establishes formation. The encounter and its ownership
are initial data; no capture law or spontaneous grouping is assumed here.
"""
    site = f'{identity}/meeting'
    return ActivePeriod(identity, arriving, {site: Contact(resident, (site, site))}, site)
