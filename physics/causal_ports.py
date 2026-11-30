"""A network of finite port periods joined by FIFO return continuations.

There is no global evolution parameter. A port period can act after one
return from each of its neighbors. A host queue chooses a topological order
of enabled actions; only messages and local cyclic words determine results.
The initial envelopes are the open reciprocal participations of mediators.
They contain no prepared response or source signal.
"""
from collections import deque
from dataclasses import dataclass, field
import random
from .period_fabric import relay_word


@dataclass
class Envelope:
    carrier: int
    continuations: list = field(default_factory=list)


class CausalPorts:
    def __init__(self, graph, *, order='fifo', seed=0):
        if order not in ('fifo', 'reverse', 'random'):
            raise ValueError('Unknown topological ordering')
        self.graph = graph
        self.order = order
        self.random = random.Random(seed)
        self.residents = list(range(len(graph.addresses)))
        next_identity = len(self.residents)
        self.channels = {}
        for a, neighbors in enumerate(graph.neighbors):
            for b in neighbors:
                self.channels[a, b] = deque([Envelope(next_identity)])
                next_identity += 1
        self.identities = next_identity
        self.ready = deque(range(len(graph.addresses)))
        self.ready_set = set(self.ready)
        self.observed_returns = [0]*len(self.residents)

    def enabled(self, at):
        return all(self.channels[other, at] for other in self.graph.neighbors[at])

    def _wake(self, at):
        if at not in self.ready_set and self.enabled(at):
            self.ready.append(at)
            self.ready_set.add(at)

    def act(self, exchange):
        if not self.ready:
            raise RuntimeError('No period has its required mutual returns')
        if self.order == 'random':
            self.ready.rotate(-self.random.randrange(len(self.ready)))
        at = self.ready.pop() if self.order == 'reverse' else self.ready.popleft()
        return self._act_reached(at, exchange)

    def act_at(self, at, exchange):
        """Choose a specified enabled return, preserving the same local law."""
        if at not in self.ready_set or not self.enabled(at):
            raise ValueError('The chosen participation has not received every prerequisite')
        self.ready.remove(at)
        return self._act_reached(at, exchange)

    def _act_reached(self, at, exchange):
        self.ready_set.remove(at)
        incoming = [(other, self.channels[other, at].popleft())
                    for other in self.graph.neighbors[at]]
        messages = [(other, value) for other, envelope in incoming
                    for value in envelope.continuations]
        outgoing = exchange(at, messages)
        # Each arrived resident occupies the participation; the old resident
        # continues back through that same owned port. No identity is created.
        self.residents[at], released = relay_word(self.residents[at],[envelope.carrier for _,envelope in incoming])
        for (other, envelope), participant in zip(incoming,released):
            envelope.carrier = participant
            envelope.continuations = outgoing.get(other, [])
            self.channels[at, other].append(envelope)
            self._wake(other)
        self.observed_returns[at] += 1
        self._wake(at)
        return at

    def inventory(self):
        values = self.residents[:]
        values.extend(e.carrier for channel in self.channels.values() for e in channel)
        return sorted(values) == list(range(self.identities))

    def local_state(self, at):
        return self.residents[at], tuple((other, tuple(e.carrier for e in self.channels[other, at]))
                                       for other in self.graph.neighbors[at])
