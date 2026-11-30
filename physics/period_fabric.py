"""Branched, tagged returns through resident periods.

A mediator is a resident and a cyclic word of reached neighbors. Complete
words can be distributed together. The reverse continuations keep the
actual split order; they restore every resident and source participant.
The finite cut is a reflecting experimental boundary, not empty space.
"""
from collections import Counter, deque
from fractions import Fraction

from .return_geometry import PortPeriods, growth_observation


def relay_word(resident, arrivals, *, folded=True):
    """Incoming occupies the participation; its old resident continues."""
    if not arrivals:
        return resident, []
    if folded:
        return arrivals[-1], [resident, *arrivals[:-1]]
    outgoing = []
    for arrived in arrivals:
        resident, arrived = arrived, resident
        outgoing.append(arrived)
    return resident, outgoing


class PeriodFabric:
    def __init__(self, graph, *, cut=0):
        self.graph = graph
        self.ports = PortPeriods(graph, cut)

    def returned(self, participants, *, source=0, folded=True):
        if participants < 1 or source in self.graph.boundary:
            raise ValueError('A positive source word must start inside the retained fabric')
        graph = self.graph
        # The first component is a participant; the second observes its
        # continuation's path length and never selects a local action.
        waiting = [[] for _ in graph.addresses]
        waiting[source] = [(i,0) for i in range(participants)]
        residents = list(range(participants,participants+len(graph.addresses)))
        original = residents[:]
        ready = deque([source])
        queued = {source}
        returns = []
        visits = Counter()
        crossings = Counter()
        edges = Counter()
        arrivals = {}
        literal_handoffs = 0
        while ready:
            at = ready.popleft()
            queued.remove(at)
            incoming, waiting[at] = waiting[at], []
            word = tuple(self.ports.words[at])
            returns.append((at,len(incoming),word))
            visits[at] += len(incoming)
            identities = [tag for tag,_ in incoming]
            residents[at], outgoing = relay_word(residents[at],identities,folded=folded)
            branches = self.ports.distribute(at,list(zip(outgoing,(length+1 for _,length in incoming))),
                                             folded=folded)
            for other, values in branches.items():
                waiting[other].extend(values)
                edges[at,other] += len(values)
                arrivals[other] = min(arrivals.get(other,values[0][1]), min(length for _,length in values))
                before, after = graph.shells[at], graph.shells[other]
                if before != after:
                    crossings[min(before,after)] += len(values)*(1 if after>before else -1)
                if other not in graph.boundary and other not in queued:
                    ready.append(other)
                    queued.add(other)
            literal_handoffs += len(incoming)
        reached = [tag for row in waiting for tag,_ in row]
        forward_conserved = sorted([*reached,*residents]) == list(range(participants+len(residents)))
        # Observe distance from this actual source, including off-center
        # sources. An offset source must not bypass the causality check.
        distances={source:0}
        frontier=deque([source])
        while frontier:
            at=frontier.popleft()
            for other in graph.neighbors[at]:
                if other not in distances:
                    distances[other]=distances[at]+1
                    frontier.append(other)
        first_paths_local=all(length>=distances[at] for at,length in arrivals.items())
        branches_executed = sum(min(count,len(word)) for _,count,word in returns)
        # A parent can receive its return only after its actual descendants.
        # Reversing the retained causal stack is one legal such ordering.
        for at,count,word in reversed(returns):
            outgoing = [None]*count
            for offset,other in enumerate(word):
                amount = len(range(offset,count,len(word)))
                if not amount:
                    continue
                values = waiting[other][-amount:]
                del waiting[other][-amount:]
                outgoing[offset::len(word)] = values
            tags = [tag for tag,_ in outgoing]
            incoming = [*tags[1:],residents[at]]
            residents[at] = tags[0]
            if waiting[at]:
                raise AssertionError('A parent returned before its later descendants')
            waiting[at] = [(tag,length-1) for tag,(_,length) in zip(incoming,outgoing)]
        source_closed = (residents==original and waiting[source]==[(i,0) for i in range(participants)]
                         and all(not row for i,row in enumerate(waiting) if i!=source))
        growth = growth_observation(graph)
        potential = [Fraction(visits[at],participants*len(neighbors))
                     for at,neighbors in enumerate(graph.neighbors)]
        holding = [sum((potential[at] for at,depth in enumerate(graph.shells) if depth==r),Fraction())/amount
                   for r,amount in enumerate(growth['shells'])]
        gradient = [sum((potential[at]-potential[other] for at,depth in enumerate(graph.shells) if depth==r
                         for other in graph.neighbors[at] if graph.shells[other]==r+1),Fraction())/amount
                    for r,amount in enumerate(growth['cuts'])]
        return dict(source_participants=participants,completed_child_returns=participants,
                    completed_source_returns=int(source_closed),source_closed=source_closed,
                    participants_conserved=forward_conserved and source_closed,
                    first_arrivals_respect_contacts=first_paths_local,
                    mediator_periods=len(residents),local_words=len(returns),branches=branches_executed,
                    literal_handoffs=2*literal_handoffs,
                    evaluated_handoffs=2*len(returns) if folded else 2*literal_handoffs,
                    cut_net_crossings=[crossings[r] for r in range(len(growth['cuts']))],
                    mean_flux=[str(Fraction(crossings[r],participants*amount)) for r,amount in enumerate(growth['cuts'])],
                    mean_holding=list(map(str,holding)),mean_neighbor_difference=list(map(str,gradient)),
                    port_phases=[list(word) for word in self.ports.words],
                    visits=[visits[at] for at in range(len(residents))])
