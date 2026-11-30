"""Counter-directed return words with explicitly retained mutual incidences.

An elastic encounter runs an owned inner/outer return word. Each old link
is handed on once; a partial inner return is undone. Product conservation
follows at completed returns. The complete owner organization is stronger
than conservation of the four binary contact types alone.
No energy, mass, velocity, square root or external time drives a transition.
"""
from collections import deque
from dataclasses import dataclass,field
from itertools import zip_longest

from .period_body import ContactCycle
from .return_weave import weave_contact


@dataclass(frozen=True)
class ReturnUnit:
    identity: tuple
    direction: int
    cycle: ContactCycle

    @classmethod
    def make(cls,owner,index,direction):
        if direction not in (-1,1):raise ValueError('A return has an oriented port')
        identity=(owner,index)
        return cls(identity,direction,ContactCycle.make(identity))

    def returned(self,*,folded=False):
        before=self.cycle.state()
        if self.cycle.waiting:raise ValueError('An unresolved encounter cannot be folded')
        if not folded:
            for _ in range(8):closed,_=self.cycle.advance()
            if not closed or self.cycle.state()!=before:raise AssertionError('Tagged return failed')
        return self.direction


@dataclass
class MutualReturn:
    identity: tuple
    owners: tuple
    waiting: set=field(default_factory=set)

    def receive(self,unit):
        if unit not in self.owners or unit in self.waiting:
            raise ValueError('A mutual return needs both different owners')
        self.waiting.add(unit)
        if len(self.waiting)==2:
            self.waiting.clear()
            return True
        return False


def interleave(positive,negative):
    word=[]
    for first,second in zip_longest(positive,negative):
        if first is not None:word.append(first)
        if second is not None:word.append(second)
    return deque(word)


class EnergyPeriod:
    def __init__(self,name,positive,negative,*,links=None):
        if not positive or not negative:raise ValueError('A retained period needs both directions')
        self.name=name
        self.positive=list(positive);self.negative=list(negative)
        if any(u.direction!=1 for u in self.positive) or any(u.direction!=-1 for u in self.negative):
            raise ValueError('A cohort must retain its directed continuations')
        if len({u.identity for u in self.units})!=len(self.units):
            raise ValueError('A participant cannot occupy two retained units')
        self.word=interleave(self.positive,self.negative)
        self.seam=self.word[0].identity
        self.pending={1:[],-1:[]}
        slots=[(p.identity,q.identity) for p in self.positive for q in self.negative]
        self.links=([MutualReturn((name,'return',i),pair) for i,pair in enumerate(slots)]
                    if links is None else list(links))
        if len(self.links)!=len(slots):raise ValueError('Retained continuation rectangle differs')
        if len({link.identity for link in self.links})!=len(self.links):
            raise ValueError('A retained continuation cannot be duplicated')
        if {link.owners for link in self.links}!=set(slots):
            raise ValueError('Every pair must be reached exactly once by actual link handovers')
        self.by_owner={u.identity:[] for u in self.units}
        for link in self.links:
            if link.waiting:raise ValueError('Cannot rebind an unfinished mutual return')
            for owner in link.owners:self.by_owner[owner].append(link)

    @classmethod
    def make(cls,name,a,b):
        return cls(name,[ReturnUnit.make(name,i,1) for i in range(a)],
                   [ReturnUnit.make(name,a+i,-1) for i in range(b)])

    @property
    def units(self):return [*self.positive,*self.negative]

    @property
    def at_seam(self):
        return self.word[0].identity==self.seam and all(not link.waiting for link in self.links)

    def advance(self,*,folded=False):
        unit=self.word[0]
        direction=unit.returned(folded=folded)
        for link in self.by_owner[unit.identity]:link.receive(unit.identity)
        self.word.rotate(-1)
        return direction,self.at_seam

    def admit(self,units):
        known={u.identity for u in self.units}
        known.update(u.identity for pending in self.pending.values() for u in pending)
        arrived=[u.identity for u in units]
        if len(set(arrived))!=len(arrived) or known.intersection(arrived):
            raise ValueError('An arrival must transfer a distinct owned continuation')
        for unit in units:self.pending[unit.direction].append(unit)

    def _install(self,positive,negative,links=None):
        pending=self.pending
        candidate=EnergyPeriod(self.name,positive,negative,links=links)
        self.__dict__.update(candidate.__dict__)
        self.pending=pending

    def scatter(self,direction):
        """Run the owned inner/outer words; only a complete return can close.

        Incomplete handovers are reversed and arrivals remain pending.
        The unvisited resident prefix continues through the outgoing port.
        """
        if not self.at_seam:return None
        incoming=self.pending[direction]
        if not incoming:return None
        along=self.positive if direction==1 else self.negative
        opposed=self.negative if direction==1 else self.positive
        extended=along+incoming
        result,weave=weave_contact(self.links,extended,opposed,direction=direction)
        if result is None:return None
        remaining,outward=result
        self.pending[direction]=[]
        if direction==1:self._install(extended,remaining,self.links)
        else:self._install(remaining,extended,self.links)
        return outward

    def emit(self,direction,amount):
        """An emitting source loses the actual retained units and their binding."""
        if not self.at_seam:raise ValueError('Emission waits for a complete own return')
        cohort=self.positive if direction==1 else self.negative
        if not 0<amount<len(cohort):raise ValueError('Emission must leave a retained period')
        outward=cohort[:amount]
        retained=cohort[amount:]
        released={unit.identity for unit in outward}
        links=[link for link in self.links if not released.intersection(link.owners)]
        if direction==1:self._install(retained,self.negative,links)
        else:self._install(self.positive,retained,links)
        return outward

    def state(self):
        return (tuple(u.identity for u in self.word),
                tuple((link.identity,link.owners,tuple(sorted(link.waiting))) for link in self.links),
                tuple((side,tuple(u.identity for u in units)) for side,units in self.pending.items()),
                tuple((u.identity,u.direction,u.cycle.state()) for u in self.units))


def capture(left,right,shared_return=None):
    """Retain a common period, optionally opening a specified common pair.

    The optional pair must name actual, opposite, arrived participants.
    Its release is a constitutive binding rule, not an inferred force law.
    """
    if not left.at_seam or not right.at_seam:raise ValueError('Capture needs closed children')
    if any(left.pending.values()) or any(right.pending.values()):raise ValueError('Pending arrivals retain their owners')
    positive=left.positive+right.positive;negative=left.negative+right.negative
    outgoing=[]
    if shared_return is not None:
        for cohort,identity in zip((positive,negative),shared_return,strict=True):
            unit=next(unit for unit in cohort if unit.identity==identity)
            cohort.remove(unit);outgoing.append(unit)
    old={frozenset(link.owners):link for child in (left,right) for link in child.links}
    name=left.name+'+'+right.name
    links=[]
    for p in positive:
        for q in negative:
            pair=(p.identity,q.identity)
            links.append(old.get(frozenset(pair)) or MutualReturn((name,'shared',*pair),pair))
    parent=EnergyPeriod(name,positive,negative,links=links)
    # Child internal words remain explicit as a retained description of the
    # completed subperiod; their energy-bearing units now belong to parent.
    parent.children=(left.state(),right.state())
    left.positive.clear();left.negative.clear();left.word.clear()
    right.positive.clear();right.negative.clear();right.word.clear()
    left.links.clear();left.by_owner.clear()
    right.links.clear();right.by_owner.clear()
    return parent,outgoing
