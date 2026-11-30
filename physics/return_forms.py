"""Exact compositional actions of reached return relations.

Forms are read from current relations. They never decide a physical encounter.
A changed successor invalidates its old form. External shared participations
are explicit cut points; an optimized passage cannot cross one atomically.
"""
from dataclasses import dataclass

from .continuation_core import Event


@dataclass(frozen=True)
class ReturnForm:
    sites: tuple
    following: tuple
    children: tuple = ()

    def __post_init__(self):
        if (not self.sites or len(self.sites) != len(self.following) or
                len(set(self.sites)) != len(self.sites) or self.following[:-1] != self.sites[1:]):
            raise ValueError('A form must preserve one contiguous simple passage')
        if self.children and (tuple(s for c in self.children for s in c.sites) != self.sites or
                              tuple(s for c in self.children for s in c.following) != self.following):
            raise ValueError('Every child must retain its actual continuation and ownership')

    @classmethod
    def discover(cls, world, first):
        word = world.orbit(first)
        leaves = tuple(cls((site,), (world.participations[site].following,)) for site in word)
        return cls(word, tuple(world.participations[s].following for s in word), leaves)

    @classmethod
    def compose(cls, *children):
        sites = tuple(s for child in children for s in child.sites)
        following = tuple(s for child in children for s in child.following)
        if not sites or len(set(sites)) != len(sites):
            raise ValueError('A simple retained passage visits each participation once')
        if following[:-1] != sites[1:]:
            raise ValueError('Composed children must retain their actual mutual continuation')
        return cls(sites, following, tuple(children))

    def valid(self, world):
        return all(world.participations[s].following == nxt for s, nxt in zip(self.sites, self.following))

    def protected(self, world, owner, boundaries=()):
        # Entire orbits reachable by other active passages are exposed. Using
        # only their present cursor would swallow a later possible encounter.
        result = set(boundaries)
        for other, passage in world.passages.items():
            if other != owner:
                result.update(world.orbit(passage.reached))
        for m in world.mutual.values():
            result.update((m.left_seam, m.right_seam))
        return result

    def apply(self, world, owner, *, boundaries=()):
        if not self.valid(world):
            raise ValueError('A changed continuation requires a new return form')
        if world.passages[owner].reached != self.sites[0]:
            raise ValueError('The owned phase has not reached this form')
        if set(self.sites) & self.protected(world, owner, boundaries):
            raise ValueError('A possible external encounter cuts this form')
        if self.following[:-1] != self.sites[1:]:
            raise ValueError('The form is not one contiguous continuation')
        passage = world.passages[owner]
        incoming = passage.resident
        residents = tuple(world.participations[s].resident for s in self.sites)
        arrivals = (incoming, *residents[:-1])
        for site, arrived in zip(self.sites, arrivals):
            world.participations[site].resident = arrived
        passage.resident = residents[-1]
        passage.reached = self.following[-1]
        if world.incoming[self.sites[0]].popleft() != owner:
            raise AssertionError('A private form lost its owned incoming continuation')
        world.incoming[passage.reached].append(owner)
        # A complete ordered trace is returned, including intermediate outgoing
        # identities. Observers can read any constituent encounter exactly.
        return tuple(Event('arrive', (owner,), (site,), (a,), (b,), (nxt,), (nxt,))
                     for site, a, b, nxt in zip(self.sites, arrivals, residents, self.following))

    def apply_nested(self, world, owner, *, boundaries=()):
        if (not self.valid(world) or world.passages[owner].reached != self.sites[0] or
                set(self.sites) & self.protected(world, owner, boundaries)):
            raise ValueError('The nested passage is not private at its reached phase')
        if not self.children:
            return self.apply(world, owner, boundaries=boundaries)
        return tuple(event for child in self.children
                     for event in child.apply_nested(world, owner, boundaries=boundaries))

    def full_returns(self, world, owner, count, *, boundaries=()):
        """Fold full tagged returns only in an isolated closed continuation.

The count is an observation horizon, never a condition in the local rule.
L visits rotate the carrier plus L residents once; L+1 such rounds restore
all identities. This consequence is proved in ScaleClosure.lean.
"""
        if type(count) is not int or count < 0:
            raise ValueError('A return horizon is a nonnegative integer')
        if (not self.valid(world) or self.following[-1] != self.sites[0] or
                world.passages[owner].reached != self.sites[0] or
                set(self.sites) & self.protected(world, owner, boundaries)):
            raise ValueError('Only a private closed return may be repeated without intermediate encounters')
        return dict(own_returns=count, contacts=count*len(self.sites)*(len(self.sites)+1),
                    unchanged=world.snapshot(), retained_form=self.sites)


class ReturnObserver:
    """Full tagged return readings. Removing this object changes no transition."""
    def __init__(self, world, owner):
        self.owner = owner
        self.sites = world.orbit(world.passages[owner].reached)
        self.initial = self.read(world)
        self.returns = 0
        self.contacts = 0

    def read(self, world):
        p = world.passages[self.owner]
        return (p.resident, p.reached, p.held,
                tuple((s, world.participations[s].resident, world.participations[s].following,
                       tuple(world.incoming[s]))
                      for s in self.sites))

    def observe(self, world, event):
        if self.owner in event.owners:
            self.contacts += int(event.kind == 'arrive')
            reading = self.read(world)
            if reading == self.initial:
                self.returns += 1


def advance_to_boundary(world, owner, *, folded, boundaries=()):
    """Advance one permitted private orbit, stopping before a protected end."""
    form = ReturnForm.discover(world, world.passages[owner].reached)
    protected = form.protected(world, owner, boundaries)
    prefix = []
    for child in form.children:
        if child.sites[0] in protected:
            break
        prefix.append(child)
    if not prefix:
        return ()
    if folded:
        return ReturnForm.compose(*prefix).apply(world, owner, boundaries=boundaries)
    return tuple(world.step(('arrive', owner)) for _ in prefix)
