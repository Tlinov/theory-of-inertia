"""A finite handover of owned continuations through two cyclic owner words.

There is no product test or search for an outgoing multiplicity. A link
visits the next participation; a completed inner owner word releases its
outer owner. Closure requires the last link to finish that inner word.
The owner-word organization is an explicit premise, not a consequence of
the four possible binary labels of a contact.
"""
from collections import deque
from dataclasses import dataclass

from .contact_motion import turn_over


@dataclass(frozen=True)
class RadialStep:
    ring: int
    before: str
    after: str
    admitted: object = None
    settled: bool = False
    emitted: tuple = ()


class RadialWeave:
    """An owned, open return refined from circle/calc/place.maude.

    Every arrival enters the youngest ring. A higher BB retains its front;
    a BB struck from below returns through BA to AA and passes the same
    unfinished continuation upward. Only completion releases the held
    participants, in arrival order. No scale number is read from a sender.

    Ring phases are the initial organization of this receiver. Pending
    participants are real owned continuations, not an integer charge.
    """
    def __init__(self, rings=('11', '00')):
        if not rings or any(r not in ('11', '00') for r in rings):
            raise ValueError('A settled receiver starts on radial sides AA or BB')
        self.rings = list(rings)
        self.waiting = deque()
        self.held = []
        self.reached = None
        self.stage = None
        self.returning = None

    @property
    def busy(self):
        return self.reached is not None or (bool(self.waiting) and self.returning is None)

    def inventory(self):
        return tuple(self.held) + tuple(self.waiting)

    def admit(self, continuation):
        if continuation.participant is None:
            raise ValueError('A radial arrival must retain an actual participant')
        if any(c.participant == continuation.participant for c in self.inventory()):
            raise ValueError('A participant already belongs to this return')
        self.waiting.append(continuation)

    def state(self):
        return (tuple(self.rings), tuple(self.waiting), tuple(self.held), self.reached, self.stage, self.returning)

    def begin_return(self):
        if self.busy or self.returning is not None:
            raise ValueError('An unfinished child keeps the enclosing return open')
        if self.held:
            self.returning = self.held[0].participant
            return True
        return False

    def continue_return(self):
        if self.returning is None or self.busy:
            raise ValueError('No retained circulation is ready')
        # The next retained resident takes the reached participation. The
        # former first resident continues at the tail; identities are moved.
        self.held.append(self.held.pop(0))
        if self.held[0].participant == self.returning:
            self.returning = None
            return True
        return False

    def advance(self):
        if self.returning is not None:
            raise ValueError('An incoming strike waits for the owned circulation')
        admitted = None
        if self.reached is None:
            if not self.waiting:
                raise ValueError('No arrived continuation permits a turn')
            admitted = self.waiting.popleft()
            self.held.append(admitted)
            self.reached, self.stage = 0, 'strike'
        ring, stage = self.reached, self.stage
        before = self.rings[ring]
        after = self.rings[ring] = turn_over(before)
        closed = False
        emitted = ()
        if stage == 'strike':
            self.stage = 'front' if before == '11' else 'return'
        elif stage == 'front':
            if '00' in self.rings[ring + 1:]:
                # AB -> BB: the arrived participant remains owned inside.
                self.reached = self.stage = None
                closed = True
            else:
                self.stage = 'outward'
        elif stage == 'outward':
            self.stage = 'release'
        elif stage in ('return', 'release'):
            if stage == 'return' and ring + 1 < len(self.rings):
                self.reached, self.stage = ring + 1, 'strike'
            else:
                emitted = tuple(self.held)
                self.held.clear()
                self.reached = self.stage = None
                closed = True
        else:
            raise AssertionError('Unknown owned continuation')
        return RadialStep(ring, before, after, admitted, closed, emitted)


class ReturnWeave:
    def __init__(self,links,along,opposed,*,direction=1):
        if not along or not opposed:raise ValueError('Both owner words must be present')
        if direction not in (1,-1):raise ValueError('The encounter must name an oriented side')
        if any(link.waiting for link in links):raise ValueError('An unfinished mutual return keeps its owners')
        self.pending=deque(links)
        self.along=deque(along)
        self.seam=along[0].identity
        self.opposed=deque(opposed)
        self.rows=[]
        self.open_row=[]
        self.trace=[]
        self.direction=direction
        self.original=tuple((link,link.owners) for link in links)

    @property
    def finished(self):return not self.pending

    @property
    def closed(self):return self.finished and not self.open_row

    def inventory(self):
        present=[*self.pending,*self.open_row,*[link for _,row in self.rows for link in row]]
        return {id(link) for link in present}=={id(link) for link,_ in self.original} and len(present)==len(self.original)

    def advance(self):
        if not self.pending:raise ValueError('No unreturned link remains')
        if not self.opposed:raise ValueError('No receiving owner remains')
        link=self.pending.popleft()
        first,second=self.along[0],self.opposed[0]
        pair=(first.identity,second.identity) if self.direction==1 else (second.identity,first.identity)
        previous=link.owners
        link.owners=pair
        self.open_row.append(link)
        self.trace.append((link.identity,previous,pair))
        self.along.rotate(-1)
        if self.along[0].identity==self.seam:
            self.rows.append((self.opposed.popleft(),self.open_row))
            self.open_row=[]

    def rollback(self):
        """Undo each tentative attachment; no arrived participant disappears."""
        for link,owners in reversed(self.original):link.owners=owners

    def run(self):
        while not self.finished:self.advance()
        if not self.closed:
            self.rollback()
            return None
        retained=[owner for owner,_ in self.rows]
        # The outgoing residents are the unvisited suffix of the outer word.
        # Existing callers use the opposite prefix as the physical port order;
        # a cyclic relabeling below preserves that order without an area test.
        return retained,list(self.opposed)


def weave_contact(links,along,opposed,*,direction=1):
    # Visit the resident word from its tail. Thus unvisited residents form
    # precisely the prefix leaving through the original outgoing port.
    weave=ReturnWeave(links,along,list(reversed(opposed)),direction=direction)
    if weave.run() is None:return None,weave
    retained=list(reversed([owner for owner,_ in weave.rows]))
    released=list(reversed(weave.opposed))
    return (retained,released),weave
