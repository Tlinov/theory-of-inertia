"""Owned arrivals and mutable return relations, without a spatial substrate.

Names identify participations; they have no distance, order or physical scale.
The initial relation is supplied, as are unfinished mutual encounters. A local
arrival retains that relation. Two reached mutual ends exchange successors.
This last operation is an explicit candidate law, not a derived force law.
"""
from collections import deque
from dataclasses import dataclass


@dataclass(frozen=True)
class Participant:
    identity: str
    side: int

    def __post_init__(self):
        if self.side not in (0, 1):
            raise ValueError('A contact side is binary')


@dataclass
class Participation:
    resident: Participant
    following: str


@dataclass
class Passage:
    resident: Participant
    reached: str
    held: bool = False


@dataclass(frozen=True)
class MutualReturn:
    identity: str
    left_seam: str
    right_seam: str
    retained: bool = False


@dataclass(frozen=True)
class Event:
    kind: str
    owners: tuple
    sites: tuple
    arrived: tuple
    released: tuple
    before: tuple
    after: tuple

    @property
    def contacts(self):
        return tuple(f'{a.side}{b.side}' for a, b in zip(self.arrived, self.released))


class ContinuationSystem:
    def __init__(self, participations, passages, mutual=(), *, incoming=None):
        self.participations = dict(participations)
        self.passages = dict(passages)
        self.mutual = {m.identity: m for m in mutual}
        self.receipts = {}
        if len(self.mutual) != len(mutual):
            raise ValueError('A mutual return has one owner')
        self.incoming = {site: deque() for site in self.participations}
        if incoming is None:
            for owner, passage in self.passages.items():
                if self.incoming[passage.reached]:
                    raise ValueError('Coincident initial arrivals require their actual owned order')
                self.incoming[passage.reached].append(owner)
        else:
            self.incoming = {site: deque(word) for site, word in incoming.items()}
        self.validate()
        self.initial_inventory = self.inventory()

    def validate(self):
        sites = set(self.participations)
        if not sites or sorted(p.following for p in self.participations.values()) != sorted(sites):
            raise ValueError('This candidate requires one owned incoming and outgoing relation per participation')
        if any(p.reached not in sites for p in self.passages.values()):
            raise ValueError('A continuation must reach an existing participation')
        if set(self.incoming) != sites:
            raise ValueError('Every participation owns its reached continuation word')
        queued = [owner for word in self.incoming.values() for owner in word]
        if sorted(queued) != sorted(name for name,p in self.passages.items() if not p.held):
            raise ValueError('Every open passage has exactly one reached owner')
        if any(self.passages[owner].reached != site for site, word in self.incoming.items() for owner in word):
            raise ValueError('An incoming continuation belongs to its reached participation')
        held = [name for name,p in self.passages.items() if p.held]
        if sorted(held) != sorted(self.receipts.values()):
            raise ValueError('Each retained departure needs its own reached receipt')
        for (relation, site), owner in self.receipts.items():
            m = self.mutual[relation]
            if site not in (m.left_seam,m.right_seam) or self.passages[owner].reached != site:
                raise ValueError('A receipt cannot close another participation')
        identities = [identity for identity, _side in self.inventory()]
        if len(set(identities)) != len(identities):
            raise ValueError('One participant cannot have two owners')
        reserved = set()
        for m in self.mutual.values():
            if m.left_seam == m.right_seam:
                raise ValueError('A mutual encounter requires two distinct ends')
            for seam in (m.left_seam, m.right_seam):
                if seam not in sites or seam in reserved:
                    raise ValueError('A reached end can await only one specific partner')
                reserved.add(seam)

    def inventory(self):
        return tuple(sorted((p.resident.identity, p.resident.side)
                            for p in (*self.participations.values(), *self.passages.values())))

    def snapshot(self):
        return (tuple(sorted((name, p.resident, p.following) for name, p in self.participations.items())),
                tuple(sorted((name, p.resident, p.reached, p.held) for name, p in self.passages.items())),
                tuple(sorted(self.mutual.items())),
                tuple(sorted((site, tuple(word)) for site, word in self.incoming.items())),
                tuple(sorted(self.receipts.items())))

    def orbit(self, first):
        """Read an actual current relation, retaining orientation and phase."""
        word, at = [], first
        while at not in word:
            word.append(at)
            at = self.participations[at].following
        if at != first:
            raise AssertionError('A conserved successor permutation cannot have a tail')
        return tuple(word)

    def components(self):
        remaining, result = set(self.participations), []
        while remaining:
            # Canonical readout only; this choice never enables a transition.
            word = self.orbit(min(remaining))
            result.append(word)
            remaining.difference_update(word)
        return tuple(result)

    def awaiting(self, owner):
        passage = self.passages[owner]
        for m in self.mutual.values():
            if (passage.reached in (m.left_seam,m.right_seam) and
                    (m.identity,passage.reached) not in self.receipts):
                return m
        return None

    def enabled(self):
        heads = {word[0] for word in self.incoming.values() if word}
        returns, resumed_sites = [], set()
        for name, m in self.mutual.items():
            if (name,m.left_seam) in self.receipts and (name,m.right_seam) in self.receipts:
                returns.append(('mutual', name))
                resumed_sites.update((m.left_seam,m.right_seam))
        # A completed owned obligation resumes before a later arrival changes
        # that same relation. An incomplete obligation does not block arrivals.
        arrivals = [('arrive', name) for name in self.passages if name in heads
                    and self.passages[name].reached not in resumed_sites]
        return tuple(arrivals + returns)

    def footprint(self, action):
        kind, name = action
        if kind == 'arrive':
            site = self.passages[name].reached
            touched = {('passage', name), ('participation', site),
                       ('incoming', site), ('incoming', self.participations[site].following)}
            # Filling the other end changes whether another arrival here is
            # permitted. Both ends share that unfinished obligation even when
            # they touch different residents and incoming queues.
            touched.update(('mutual', m.identity) for m in self.mutual.values()
                           if site in (m.left_seam, m.right_seam))
            return frozenset(touched)
        m = self.mutual[name]
        owners = (self.receipts[name,m.left_seam],self.receipts[name,m.right_seam])
        return frozenset((('passage', owners[0]), ('passage', owners[1]),
                          ('participation', m.left_seam), ('participation', m.right_seam),
                          ('mutual', name), ('incoming', m.left_seam), ('incoming', m.right_seam),
                          ('incoming', self.participations[m.left_seam].following),
                          ('incoming', self.participations[m.right_seam].following)))

    def _arrive(self, owner):
        passage = self.passages[owner]
        site = passage.reached
        reached = self.participations[site]
        if not self.incoming[site] or self.incoming[site][0] != owner:
            raise ValueError('A later arrival cannot overtake its preceding owned continuation')
        self.incoming[site].popleft()
        incoming, released = passage.resident, reached.resident
        reached.resident, passage.resident = incoming, released
        awaited = self.awaiting(owner)
        if awaited is not None:
            passage.held = True
            self.receipts[awaited.identity,site] = owner
        else:
            passage.reached = reached.following
            self.incoming[passage.reached].append(owner)
        return site, incoming, released

    def step(self, action):
        if action not in self.enabled():
            raise ValueError('The required owned return has not arrived')
        kind, name = action
        if kind == 'arrive':
            site = self.passages[name].reached
            following = self.participations[site].following
            _, incoming, released = self._arrive(name)
            return Event(kind, (name,), (site,), (incoming,), (released,), (following,), (following,))
        m = self.mutual[name]
        owners = self.receipts[name,m.left_seam],self.receipts[name,m.right_seam]
        left, right = self.participations[m.left_seam], self.participations[m.right_seam]
        before = left.following, right.following
        # Both arrivals have already occupied their participation. Their old
        # residents were retained as owned unfinished departures. Completing
        # the mutual return resumes these departures through exchanged links.
        left.following, right.following = right.following, left.following
        for owner, following in zip(owners,(left.following,right.following)):
            passage = self.passages[owner]
            passage.reached, passage.held = following, False
            self.incoming[following].append(owner)
        if not m.retained:
            del self.mutual[name]
        del self.receipts[name,m.left_seam]
        del self.receipts[name,m.right_seam]
        return Event(kind, owners, (m.left_seam,m.right_seam), (),
                     (), before, (left.following, right.following))

    def request(self, encounter):
        """Admit an explicit unfinished relation; it is part of the input state."""
        if encounter.identity in self.mutual:
            raise ValueError('The same mutual return is already pending')
        candidate = dict(self.mutual)
        self.mutual[encounter.identity] = encounter
        try:
            self.validate()
        except ValueError:
            self.mutual = candidate
            raise


def seed_periods(words, *, phases=None, mutual=()):
    """An experimental initial relation, with arbitrary positive word lengths.

There is no lattice, fixed body instruction word, mass, force or elapsed time.
Every resident and every carried participant has a distinct conserved identity.
"""
    sites, passages = {}, {}
    for name, sides in words.items():
        if not sides:
            raise ValueError('An initial period must have a participation')
        addresses = [f'{name}/{i}' for i in range(len(sides))]
        for i, side in enumerate(sides):
            sites[addresses[i]] = Participation(Participant(f'{name}:resident:{i}', side),
                                               addresses[(i+1) % len(sides)])
        phase = (phases or {}).get(name, 0) % len(sides)
        passages[name] = Passage(Participant(f'{name}:open', 1), addresses[phase])
    return ContinuationSystem(sites, passages, mutual)
