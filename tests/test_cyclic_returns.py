from copy import deepcopy
from itertools import permutations
import random
import unittest

from physics.cyclic_ports import CyclicPorts
from physics.return_geometry import contact_return_orbit
from physics.return_particles import ReturnParticles


def network_state(n):
    return n.residents, n.channels, n.ready, n.ready_set, n.observed_returns, n.phase


class CyclicReturns(unittest.TestCase):
    def test_relay_word_power_preserves_every_carrier_and_queue(self):
        rng = random.Random(630142)
        for radius in (2, 3):
            graph = contact_return_orbit(radius)
            for count in (0, 1, 2, 19):
                a = CyclicPorts(graph)
                tags = list(range(a.identities))
                rng.shuffle(tags)
                n = len(a.residents)
                a.residents[:] = tags[:n]
                for q, tag in zip(a.channels.values(), tags[n:]):
                    q[0].carrier = tag
                b = deepcopy(a)
                for _ in range(n * count):
                    a.act(lambda at, incoming: {})
                b.advance_quiet_rounds(count)
                self.assertEqual(network_state(a), network_state(b))

    def test_pending_message_and_partial_word_cut_the_form(self):
        n = CyclicPorts(contact_return_orbit(2))
        next(iter(n.channels.values()))[0].continuations.append('actual pending message')
        before = deepcopy(network_state(n))
        with self.assertRaises(ValueError):
            n.advance_quiet_rounds(10)
        self.assertEqual(network_state(n), before)
        next(iter(n.channels.values()))[0].continuations.clear()
        n.act(lambda at, incoming: {})
        with self.assertRaises(ValueError):
            n.advance_quiet_rounds(10)

    def test_native_cyclic_control_uses_the_same_enabled_actions(self):
        from physics.native_ports import NativePorts
        graph = contact_return_orbit(2)
        a, b = CyclicPorts(graph), NativePorts(graph, (), cyclic=True)
        for _ in range(3 * len(graph.addresses)):
            self.assertEqual(a.act(lambda at, incoming: {}),
                             b.act(lambda at, incoming: ({}, False, False)))
        state = b.snapshot()
        self.assertEqual(a.residents, state['residents'])
        self.assertEqual(a.channels, state['channels'])
        self.assertEqual(list(a.ready), state['ready'])
        self.assertEqual(a.observed_returns, state['observed_returns'])

    def test_native_fold_preserves_subsequent_messages_and_rejects_bad_form(self):
        from physics.native_ports import NativePorts
        graph = contact_return_orbit(2)
        a, b = CyclicPorts(graph), NativePorts(graph, range(len(graph.addresses)), cyclic=True)
        n = len(graph.addresses)
        for _ in range(17*n):
            a.act(lambda at, incoming: {})
        b.advance_quiet_rounds(17)
        before = b.snapshot()
        with self.assertRaises(ValueError):
            b.module.fold_quiet(b.handle, ((0, 0),), tuple(a.ready), 3)
        self.assertEqual(b.snapshot(), before)
        with self.assertRaises(OverflowError):
            b.advance_quiet_rounds(2**64-1)
        self.assertEqual(b.snapshot(), before)
        logs = [[], []]
        for step in range(3*n):
            def exchange(at, incoming, *, which):
                logs[which].append((at, incoming))
                return {graph.neighbors[at][0]: [('named', step)]} if at == 0 else {}
            self.assertEqual(a.act(lambda at, incoming: exchange(at, incoming, which=0)),
                b.act(lambda at, incoming: (exchange(at, incoming, which=1), True, False)))
        self.assertEqual(logs[0], logs[1])
        state = b.snapshot()
        self.assertEqual(a.channels, state['channels'])
        self.assertEqual(a.residents, state['residents'])
        self.assertEqual(list(a.ready), state['ready'])

    def test_whole_world_fold_stops_before_every_actual_event(self):
        from checks.verify_compiled_returns import normalize
        graph = contact_return_orbit(2)
        placements = {n: graph.locate(p) for n, p in {
            'A': (0, 0, 0, 0), 'B': (1, -1, 0, 0), 'C': (0, 1, -1, 0)}.items()}
        opts = dict(order='cyclic', native=False, field=False, reference_returns=3,
                    prepare_returns=3, cores={'A': 2, 'B': 3, 'C': 4},
                    phases={'A': 5, 'B': 2, 'C': 7},
                    impacts={'B': (('A', (1, 0)), ('A', (0, 1)), ('A', (1, 0)))})
        a = ReturnParticles(graph, placements, folded=False, **opts)
        b = ReturnParticles(graph, placements, folded=True, **opts)
        actions = 0
        while not a.reader.complete and actions < 150_000:
            skip = b.fold_quiet_rounds(150_000-actions)
            if skip:
                for _ in range(skip):
                    a.advance()
                self.assertEqual(network_state(a.network), network_state(b.network))
                self.assertEqual(normalize(a.bodies), normalize(b.bodies))
                self.assertEqual(a.contacts, b.contacts)
            else:
                self.assertEqual(a.advance(), b.advance())
            self.assertEqual(a.reader.complete, b.reader.complete)
            actions += skip or 1
        self.assertTrue(a.reader.complete)
        self.assertGreater(b.world_folds, 0)
        self.assertGreater(b.folded_world_actions, len(graph.addresses))
        left, right = a.report(), b.report()
        left.pop('evaluated_body_contacts'); right.pop('evaluated_body_contacts')
        self.assertEqual(normalize(left), normalize(right))
        self.assertEqual(network_state(a.network), network_state(b.network))


if __name__ == '__main__':
    unittest.main()
