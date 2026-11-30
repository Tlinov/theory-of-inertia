"""A parent return retains its children's directed continuations.

Opposite continuations close inside the parent. The unmatched continuation
visits every retained child before relocating the whole form. Queued child
receipts, internal gate phases and participant identities remain owned.
"""
from collections import Counter, deque
from fractions import Fraction

from .return_work import inventory


def external_word(children):
    """Borrow the unmatched word; matched participants remain in their children."""
    waiting={}
    for child in children:
        for credit in child.open_steps:
            reverse=credit.port[1],credit.port[0]
            if waiting.get(reverse):waiting[reverse].popleft()
            else:waiting.setdefault(credit.port,deque()).append(credit)
    return tuple(credit for port in sorted(waiting) for credit in waiting[port])


class CollectivePeriod:
    def __init__(self,children,predecessors=()):
        self.children=tuple(sorted(children,key=lambda body:body.name))
        self.names=tuple(body.name for body in self.children)
        # Older parent gates and unmatched child receipts become retained
        # internal continuations of the larger parent, not erased history.
        self.predecessors=tuple(predecessors)
        self.receipts={name:deque() for name in self.names}
        participants=tuple((body.name,half,child) for half in (0,1)
                           for body in self.children for child in range(len(body.cores)))
        self.seam=participants[0]
        self.gates={(a,b):deque(participants) for a in range(4) for b in range(4) if a!=b}
        self.pending=deque()

    def receive(self,body,event):
        self.receipts[body.name].append((event,tuple(body.cores[0].word)))
        while all(self.receipts.values()):
            for receipts in self.receipts.values():receipts.popleft()
            for credit in external_word(self.children):
                gate=self.gates[credit.port]
                gate.rotate(-1)
                if gate[0]==self.seam:self.pending.append(credit.port)

    def energy_reading(self):
        """Observe preserved child work and its positive internal difference."""
        parts=[(len(body.cores),inventory(Counter(c.port for c in body.open_steps))) for body in self.children]
        mass=sum(m for m,p in parts)
        momentum=[sum(p[i] for m,p in parts) for i in range(4)]
        total=sum((Fraction(sum(v*v for v in p),4*m) for m,p in parts),Fraction())
        translated=Fraction(sum(v*v for v in momentum),4*mass)
        # This reads the pairwise discrepancy of the retained child words.
        relative=sum((Fraction(sum((n*p[k]-m*q[k])**2 for k in range(4)),4*m*n*mass)
                      for i,(m,p) in enumerate(parts) for n,q in parts[i+1:]),Fraction())
        return dict(children=self.names,retained_children=mass,momentum=momentum,
                    retained_work=str(total),translation_work=str(translated),internal_work=str(relative),
                    decomposition_exact=total==translated+relative,
                    pending_transfers=list(self.pending),
                    retained_parent_forms=[group.names for group in self.predecessors])
