"""Formation from two consecutive owned mutual returns in a shared fabric.

The initial fabric has individual periods and ungrouped participations. Each
reached participation retains its outward continuation while the actual caller
and resident finish their mutual return. The first closed return requests its
confirmation. Equal consecutive closed return actions transfer ownership to a
new period, which then takes the retained outward continuation.

This confirmation/admission rule is explicit. It is not inferred from the four
contact labels alone. No pair names, widths or global turn counts select it.
"""
from dataclasses import dataclass, replace

from .active_returns import (ActivePeriod, Contact, Departure, Exchange, OpenReturn,
                             ReturnClaim, Returned, Resumed, handover, returned_continuation)
from .active_return_forms import RetainedReturn, advance, descendants


@dataclass
class Participation:
    resident: ActivePeriod
    following: str


@dataclass(frozen=True)
class ClosedAction:
    participation: str
    members: tuple
    boundary: tuple
    outward: str
    word: tuple


@dataclass(frozen=True)
class MutualClosed:
    participation: str
    members: tuple
    restored: bool
    complete: bool
    confirms_previous: bool


@dataclass(frozen=True)
class Formed:
    owner: tuple
    participation: str
    members: tuple
    following: str | None


def physical_event(event):
    # Formation flags are observer readouts. Resetting them cannot change the
    # matching of a retained physical return or create a different whole.
    return replace(event, first_formation=False) if isinstance(event, Returned) else event


class ReturnFabric:
    def __init__(self, carrier, participations, reached):
        self.carrier = carrier
        self.participations = dict(participations)
        self.reached = reached
        self.origin = None
        self.claim = None
        self.unreturned = set()
        self.departure = None
        self.before = None
        self.word = []
        self.previous = None
        self.retained = {}  # Optional execution cache; not a formation condition.
        self.validate()

    def roots(self):
        return (self.carrier, *(p.resident for p in self.participations.values()))

    def inventory(self):
        return tuple(sorted(leaf for root in self.roots() for leaf in root.inventory()))

    def validate(self):
        owned = set()
        for period in self.roots():
            if not isinstance(period, ActivePeriod):
                raise ValueError('The shared fabric contains actual periods')
            period.validate(owned)
        sites = set(self.participations)
        if any((kind,site) in owned for site in sites for kind in ('meeting','return')):
            raise ValueError('A participation return identity must not alias an existing participant')
        if not sites:
            if self.reached is not None:
                raise ValueError('A fully retained fabric has no remaining external participation')
        else:
            if self.reached not in sites or {p.following for p in self.participations.values()} != sites:
                raise ValueError('Outward continuations must belong to the shared fabric')
            visited, site = set(), self.reached
            while site not in visited:
                visited.add(site)
                site = self.participations[site].following
            if visited != sites:
                raise ValueError('This experiment requires one connected outward return')
        if self.departure is not None and self.carrier.identity != self.departure.participant:
            raise ValueError('An unfinished departure retains its actual child')

    def _boundary(self):
        resident = self.participations[self.reached].resident
        return (self.carrier.identity, self.carrier.physical(), resident.identity, resident.physical())

    def physical(self):
        return ((self.carrier.identity, self.carrier.physical()), self.reached,
                tuple((site,p.resident.identity,p.resident.physical(),p.following)
                      for site,p in sorted(self.participations.items())),
                self.origin, self.claim, tuple(sorted(self.unreturned)), self.departure,
                self.before, tuple(self.word), self.previous)

    def _begin(self):
        site = self.reached
        self.origin = OpenReturn(self.carrier.identity, site, self.carrier.side)
        self.claim = ReturnClaim(site, self.participations[site].resident.identity)
        self.before = self._boundary()
        self.word = []

    def _append(self, events):
        self.word.extend(physical_event(e) for e in events)

    def _finish(self):
        if (self.departure is not None or self.unreturned or self.origin is None or
                (self.carrier.identity,self.reached) != (self.origin.participant,self.origin.reached)):
            return ()
        site = self.reached
        meeting = self.participations[site]
        members = (self.carrier.identity, meeting.resident.identity)
        returned = {e.owner for e in self.word if isinstance(e,Returned) and e.full_participation}
        complete = all(name in returned for name in members) and all(
            e.full_participation for e in self.word if isinstance(e,Returned))
        restored = self.before == self._boundary()
        action = ClosedAction(site,members,self._boundary(),meeting.following,tuple(self.word))
        confirms = complete and restored and self.previous == action
        event = MutualClosed(site,members,restored,complete,confirms)
        if confirms:
            promoted = self._promote(action)
            self.origin = self.claim = self.departure = self.before = None
            self.word = []
            return (event,*promoted)
        # An unfinished or changed return cannot confirm an older candidate.
        # Only this last actual closed action is retained, never a frequency.
        self.previous = action if complete and restored else None
        self.origin = self.claim = self.departure = self.before = None
        self.word = []
        return (event,)

    def _promote(self, action):
        site = action.participation
        meeting = self.participations[site]
        if (self.unreturned or self.departure is not None or self.origin is None or
                self.previous != action or self.before != action.boundary or
                tuple(self.word) != action.word or self._boundary() != action.boundary):
            raise ValueError('Only a second actual closed return may transfer ownership')
        identity = ('return',site)
        if any(p.identity==identity for root in self.roots() for p in descendants(root)):
            raise ValueError('The new whole requires an unowned identity')
        whole = ActivePeriod(identity,self.carrier,
                             {site:Contact(meeting.resident,(site,site))},site)
        whole.formed = True
        returned = Returned(identity,whole.carrier.identity,site,
                            (meeting.resident.identity,),True,whole.side,True)
        # Rebind only the enclosing action's owner. All actual child events,
        # their phases and the encounter order remain unchanged.
        owner = ('meeting',site)
        word = tuple(replace(e,owner=identity) if e.owner==owner else e for e in action.word)
        future = (*word,replace(returned,first_formation=False))
        self.retained[identity] = RetainedReturn(identity,whole.physical(),future,
            frozenset(p.identity for p in descendants(whole)))
        outward = meeting.following
        del self.participations[site]
        for other in self.participations.values():
            if other.following == site:
                other.following = outward
        self.carrier = whole
        self.reached = outward if self.participations else None
        self.previous = None
        return (Formed(identity,site,action.members,self.reached),returned)

    def step(self, *, folded=False, exposed=()):
        if self.reached is None:
            form = self.retained.get(self.carrier.identity) if folded else None
            if form is not None and form.applicable(self.carrier,exposed):
                return form.apply(self.carrier,exposed)
            return advance(self.carrier,self.retained if folded else None,exposed=exposed)
        if self.departure is not None:
            child = self.carrier
            form = self.retained.get(child.identity) if folded else None
            if form is not None and form.applicable(child,exposed):
                events = form.apply(child,exposed)
            else:
                events = advance(child,self.retained if folded else None,exposed=exposed)
            self._append(events)
            returned = next((e for e in events if isinstance(e,Returned) and e.owner==child.identity),None)
            if returned is None:
                return events
            held = self.departure
            self.reached = returned_continuation(held,child,returned)
            self.departure = None
            resumed = Resumed(('meeting',self.reached),child.identity,held.participation,self.reached)
            self._append((resumed,))
            return (*events,resumed,*self._finish())
        if self.origin is None:
            self._begin()
        site = self.reached
        incoming = self.carrier
        self.carrier,sides = handover(incoming,self.participations[site])
        if incoming.identity == self.claim.resident:
            self.unreturned.discard(site)
        else:
            self.unreturned.add(site)
        self.departure = Departure(site,self.carrier.identity,(site,site))
        event = Exchange(('meeting',site),site,incoming.identity,self.carrier.identity,
                         *sides,None,self.carrier.identity)
        self._append((event,))
        return (event,)
