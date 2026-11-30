from copy import deepcopy
from itertools import permutations
import random
import unittest

from physics.compiled_incidence import CompiledIncidenceOrbit, return_form
from physics.incidence_returns import IncidenceOrbit, Participation, ReturnDebt
from physics.incidence_body import IncidenceBody
from physics.period_body import OpenReturn


class CompiledReturns(unittest.TestCase):
    def test_forms_are_shared_while_owners_and_phases_remain_distinct(self):
        a = CompiledIncidenceOrbit('A', (0, 1), [Participation('B', (1, 0))])
        b = CompiledIncidenceOrbit('C', (0, 1), [Participation('D', (1, 0))])
        self.assertIs(a.form, b.form)
        a.advance_cut(3)
        self.assertNotEqual(a.state()[4], b.state()[4])
        self.assertEqual(b.pending[0].carrier, ('C', 'continuing'))

    def test_private_cuts_preserve_all_tags_and_odd_halves(self):
        rng = random.Random(871032)
        ports = tuple(permutations(range(4), 2))
        for trial in range(100):
            word = tuple(Participation((trial, i), rng.choice(ports))
                         for i in range(rng.randrange(1, 18)))
            p = rng.choice(ports)
            a, b = IncidenceOrbit('p', p, word), CompiledIncidenceOrbit('p', p, word)
            for _ in range(12):
                n = rng.randrange(15)
                expected = a.advance_many(n)
                actual = b.advance_cut(n)
                self.assertEqual(actual.microsteps, len(expected))
                self.assertEqual(a.state(), b.state())
                if a.closed:
                    a.restart(); b.restart()

    def test_interruption_rebinding_departure_and_remote_receipt(self):
        for cut in range(13):
            word = [Participation('q', (1, 0)), Participation('r', (2, 3))]
            a = IncidenceOrbit('p', (0, 1), word)
            b = CompiledIncidenceOrbit('p', (0, 1), word)
            a.advance_many(cut); b.advance_cut(cut)
            for o in (a, b):
                o.attach(Participation('new', (0, 2)))
            da, db = ReturnDebt('q', a.detach('q')), ReturnDebt('q', b.detach('q'))
            self.assertEqual(da.state(), db.state())
            self.assertEqual(len(a.advance_many(100)), b.advance_cut(100).microsteps)
            self.assertEqual(a.state(), b.state())
            while not da.complete:
                self.assertEqual(da.advance(), db.advance())
            self.assertEqual(a.state(), b.state())
            # Completing the travelling copy has not delivered its receipt.
            self.assertEqual(len(a.advance_many(100)), b.advance_cut(100).microsteps)
            self.assertEqual(a.state(), b.state())
            da.acknowledge(); db.acknowledge()
            self.assertEqual(a.advance_many(100), b.advance_many(100))
            self.assertEqual(a.state(), b.state())
            a.restart(); b.restart()
            self.assertEqual(a.state(), b.state())

    def test_materialized_half_return_retains_object_identity(self):
        o = CompiledIncidenceOrbit('p', (0, 1), [Participation('q', (1, 0))])
        e = o.pending[0]
        o.advance_cut(1)
        self.assertIs(e, o.pending[0])
        self.assertTrue(e.outward)
        o.advance_cut(2)
        self.assertTrue(e.returned)
        self.assertIs(e, o.crossed[0])
        self.assertTrue(o.pending[0].outward)

    def test_whole_body_first_prediction_and_every_event_cut(self):
        rng = random.Random(739104)
        for _ in range(60):
            cores, phase = rng.randrange(1, 5), rng.randrange(8)
            literal = IncidenceBody.make('A', cores=cores, phase=phase, folded=False)
            compiled = IncidenceBody.make('A', cores=cores, phase=phase, folded=True)
            initial = rng.randrange(80)
            for _ in range(initial):
                self.assertEqual(literal.advance(), compiled.advance())
            steps = rng.randrange(1, 700)
            expected_events, expected_contacts = [], 0
            for n in range(1, steps + 1):
                event = literal.advance()
                expected_contacts += literal.last_microcontacts
                if event:
                    expected_events.append((n, event))
            result = compiled.advance_private(steps)
            events = sorted((r.first + k * r.stride, r.kind)
                            for r in result.events for k in range(r.count))
            self.assertEqual(events, expected_events)
            self.assertEqual(result.microcontacts, expected_contacts)
            self.assertEqual(compiled.last_microcontacts, literal.last_microcontacts)
            self.assertEqual(compiled.state(), literal.state())

    def test_billion_step_then_actual_intervention(self):
        o = IncidenceBody.make('A', folded=True)
        initial = o.state()
        r = o.advance_private(1_000_000_000)
        self.assertEqual(r.complete_returns, 62_500_000)
        self.assertEqual(o.state(), initial)
        # An intervention follows the reached cut and creates its actual debts.
        o.retain((1, 0), 'B', ('B', 0))
        before = o.state()
        with self.assertRaises(ValueError):
            o.advance_private(100)
        self.assertEqual(o.state(), before)
        self.assertTrue(o.open_orbits)

    def test_delivered_debts_keep_their_old_cut_until_the_next_return(self):
        bodies = [IncidenceBody.make('A', folded=folded) for folded in (False, True)]
        for body in bodies:
            body.retain((1, 0), 'B', ('B', 0))
            for _ in range(3):
                body.advance()
            cancelled = body.retain((0, 1), 'C', ('C', 0))
            for credit in cancelled:
                for debt in credit.debts:
                    while not debt.complete:
                        debt.advance()
                    debt.acknowledge()
        self.assertEqual(bodies[0].state(), bodies[1].state())
        events, contacts = [], 0
        for n in range(1, 103):
            event = bodies[0].advance()
            contacts += bodies[0].last_microcontacts
            if event: events.append((n, event))
        result = bodies[1].advance_private(102)
        actual = sorted((r.first + k*r.stride, r.kind) for r in result.events for k in range(r.count))
        self.assertEqual(actual, events)
        self.assertEqual(result.microcontacts, contacts)
        self.assertEqual(bodies[0].last_microcontacts, bodies[1].last_microcontacts)
        self.assertEqual(bodies[0].state(), bodies[1].state())


if __name__ == '__main__':
    unittest.main()
