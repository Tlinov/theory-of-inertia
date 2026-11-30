"""Compile an admissible causal word of mediator returns.

Every node acts once in a fixed order. Starting with one envelope per
directed port, an incoming queue has one or two envelopes before its node
acts; afterwards every queue again has one. Thus this is an admissible
topological ordering of CausalPorts, independent of payload contents.
Only payload-free whole words can be raised to a power here.
"""
from collections import deque
from dataclasses import dataclass

from .causal_ports import CausalPorts


@dataclass(frozen=True)
class RelayForm:
    cycles: tuple
    ready_after: tuple
    slots: int

    @classmethod
    def compile(cls, graph):
        # Distinct symbolic tags identify every source of the composed action.
        # Only the local handover law acts; no future body trajectory is read.
        symbolic = CyclicPorts(graph)
        for _ in graph.addresses:
            symbolic.act(lambda at, messages: {})
        if any(len(q) != 1 for q in symbolic.channels.values()):
            raise AssertionError('The causal word did not close its queue shape')
        action = tuple(symbolic.residents) + tuple(q[0].carrier for q in symbolic.channels.values())
        if sorted(action) != list(range(len(action))):
            raise AssertionError('The composed return lost a named carrier')
        seen, cycles = set(), []
        for start in range(len(action)):
            if start in seen:
                continue
            at, cycle = start, []
            while at not in seen:
                seen.add(at)
                cycle.append(at)
                at = action[at]
            if at != start:
                raise AssertionError('The relay action is not a permutation')
            cycles.append(tuple(cycle))
        return cls(tuple(cycles), tuple(symbolic.ready), len(action))

    def apply(self, values, count):
        if len(values) != self.slots:
            raise ValueError('The reached network has a different owned shape')
        result = [None] * len(values)
        for cycle in self.cycles:
            shift = count % len(cycle)
            for index, target in enumerate(cycle):
                result[target] = values[cycle[(index + shift) % len(cycle)]]
        return result


class CyclicPorts(CausalPorts):
    def __init__(self, graph):
        super().__init__(graph)
        self.phase = 0
        self.form = None

    def act(self, exchange):
        at = self.act_at(self.phase, exchange)
        self.phase = (self.phase + 1) % len(self.residents)
        return at

    def quiet_seam(self):
        return self.phase == 0 and all(len(q) == 1 and not q[0].continuations
                                       for q in self.channels.values())

    def advance_quiet_rounds(self, count):
        if count < 0 or not self.quiet_seam():
            raise ValueError('A relay fold needs a reached payload-free whole word')
        if count == 0:
            return 0
        if self.form is None:
            self.form = RelayForm.compile(self.graph)
        values = self.residents + [q[0].carrier for q in self.channels.values()]
        after = self.form.apply(values, count)
        n = len(self.residents)
        self.residents[:] = after[:n]
        for queue, carrier in zip(self.channels.values(), after[n:]):
            queue[0].carrier = carrier
        self.observed_returns[:] = [v + count for v in self.observed_returns]
        self.ready = deque(self.form.ready_after)
        self.ready_set = set(self.ready)
        return count * n
