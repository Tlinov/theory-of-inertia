"""Formation, future-sensitive folding, ownership and causal independence."""
from collections import deque
from copy import deepcopy
from itertools import product
import unittest

from physics.continuation_core import MutualReturn, seed_periods
from physics.return_forms import ReturnForm, ReturnObserver, advance_to_boundary


class ScaleClosure(unittest.TestCase):
    def test_one_identity_cannot_be_owned_twice_with_different_sides(self):
        from physics.continuation_core import ContinuationSystem, Participation, Passage, Participant
        with self.assertRaisesRegex(ValueError, 'two owners'):
            ContinuationSystem({'x':Participation(Participant('same',0),'x')},
                               {'open':Passage(Participant('same',1),'x')})

    def test_arbitrary_lengths_complete_actual_tagged_return(self):
        for size in range(1, 9):
            world = seed_periods({'A': [i % 2 for i in range(size)]})
            before = world.snapshot()
            observer = ReturnObserver(world, 'A')
            for index in range(size * (size+1)):
                observer.observe(world, world.step(('arrive', 'A')))
                self.assertEqual(world.inventory(), world.initial_inventory)
                self.assertEqual(observer.returns, int(index == size*(size+1)-1))
            self.assertEqual(world.snapshot(), before)

    def test_detailed_nested_and_folded_all_phases_and_bits(self):
        for size in range(1, 6):
            for bits in product((0, 1), repeat=size):
                for phase in range(size):
                    raw = seed_periods({'A': bits}, phases={'A': phase})
                    nested, flat = deepcopy(raw), deepcopy(raw)
                    form = ReturnForm.discover(raw, raw.passages['A'].reached)
                    trace = tuple(raw.step(('arrive', 'A')) for _ in range(size))
                    self.assertEqual(form.apply_nested(nested, 'A'), trace)
                    self.assertEqual(form.apply(flat, 'A'), trace)
                    self.assertEqual(raw.snapshot(), nested.snapshot())
                    self.assertEqual(raw.snapshot(), flat.snapshot())

    def test_higher_grouping_preserves_future_not_just_one_return(self):
        worlds = [seed_periods({'A': [1, 0, 0, 1, 0]}) for _ in range(3)]
        leaves = ReturnForm.discover(worlds[0], 'A/0').children
        nested = ReturnForm.compose(ReturnForm.compose(*leaves[:2]),
                                    ReturnForm.compose(*leaves[2:]))
        flat = ReturnForm.compose(*leaves)
        for _ in range(19):
            raw = tuple(worlds[0].step(('arrive', 'A')) for _ in leaves)
            self.assertEqual(nested.apply_nested(worlds[1], 'A'), raw)
            self.assertEqual(flat.apply(worlds[2], 'A'), raw)
            self.assertEqual(worlds[0].snapshot(), worlds[1].snapshot())
            self.assertEqual(worlds[0].snapshot(), worlds[2].snapshot())

    def test_mutual_waits_for_actual_other_end_then_joins_and_invalidates(self):
        encounter = MutualReturn('AB', 'A/0', 'B/1')
        world = seed_periods({'A': [1, 0], 'B': [0, 1, 1]}, mutual=(encounter,))
        old = ReturnForm.discover(world, 'A/0')
        with self.assertRaises(ValueError): world.step(('mutual', 'AB'))
        world.step(('arrive', 'A'))
        with self.assertRaises(ValueError): world.step(('arrive', 'A'))
        world.step(('arrive', 'B'))
        with self.assertRaises(ValueError): world.step(('mutual', 'AB'))
        world.step(('arrive', 'B'))
        world.step(('mutual', 'AB'))
        self.assertEqual([len(c) for c in world.components()], [5])
        self.assertFalse(old.valid(world))
        self.assertEqual(world.inventory(), world.initial_inventory)
        world.validate()

    def test_same_reached_rule_splits_a_common_period(self):
        world = seed_periods({'A': [1, 0], 'B': [0, 1, 1]},
                            mutual=(MutualReturn('join', 'A/0', 'B/0'),))
        world.step(('arrive', 'A')); world.step(('arrive', 'B'))
        world.step(('mutual', 'join'))
        world.request(MutualReturn('split', 'A/0', 'B/0'))
        for _ in range(20):
            if ('mutual', 'split') in world.enabled():
                world.step(('mutual', 'split'))
                break
            world.step(world.enabled()[0])
        self.assertEqual(sorted(map(len, world.components())), [2, 3])
        self.assertEqual(world.inventory(), world.initial_inventory)

    def test_independent_events_commute_even_with_pending_mutual_return(self):
        world = seed_periods({'A': [1, 0, 1], 'B': [0, 1, 0], 'C': [1, 0]},
                            mutual=(MutualReturn('AB', 'A/2', 'B/2'),))
        events = world.enabled()
        for a in events:
            for b in events:
                if world.footprint(a).isdisjoint(world.footprint(b)):
                    left, right = deepcopy(world), deepcopy(world)
                    first, second = left.step(a), right.step(b)
                    self.assertEqual(left.step(b), second)
                    self.assertEqual(right.step(a), first)
                    self.assertEqual(left.snapshot(), right.snapshot())

    def test_fold_cuts_before_every_possible_external_arrival(self):
        world = seed_periods({'A': [1, 0, 1, 0], 'B': [0, 1]},
                            mutual=(MutualReturn('AB', 'A/2', 'B/1'),))
        raw = deepcopy(world)
        full = ReturnForm.discover(world, 'A/0')
        with self.assertRaises(ValueError): full.apply(world, 'A')
        self.assertEqual(advance_to_boundary(world, 'A', folded=True),
                         advance_to_boundary(raw, 'A', folded=False))
        self.assertEqual(world.passages['A'].reached, 'A/2')
        self.assertEqual(world.snapshot(), raw.snapshot())
        world.step(('arrive', 'B')); raw.step(('arrive', 'B'))
        world.step(('arrive', 'A')); raw.step(('arrive', 'A'))
        world.step(('arrive', 'B')); raw.step(('arrive', 'B'))
        self.assertEqual(world.step(('mutual', 'AB')), raw.step(('mutual', 'AB')))
        self.assertEqual(world.snapshot(), raw.snapshot())
        # Its successor reaches the same cycle, even if the cursor is elsewhere.
        new = ReturnForm.discover(world, world.passages['A'].reached)
        with self.assertRaises(ValueError): new.apply(world, 'A')

    def test_billion_private_returns_preserve_full_state_and_pending_outside(self):
        world = seed_periods({'A': [1, 0, 1], 'B': [0, 1], 'C': [1]},
                            mutual=(MutualReturn('BC', 'B/1', 'C/0'),))
        form = ReturnForm.discover(world, 'A/0')
        before = world.snapshot()
        reading = form.full_returns(world, 'A', 10**9)
        self.assertEqual(reading['contacts'], 12*10**9)
        self.assertEqual(world.snapshot(), before)
        detailed = deepcopy(world)
        for _ in range(12*7): detailed.step(('arrive', 'A'))
        self.assertEqual(world.snapshot(), detailed.snapshot())
        with self.assertRaises(ValueError): form.full_returns(world, 'A', 1, boundaries=['A/1'])

    def test_diagnostics_are_absent_from_the_physical_law(self):
        left = seed_periods({'A': [1, 0, 1]})
        right = deepcopy(left)
        observer = ReturnObserver(left, 'A')
        for index in range(71):
            observer.returns = -index*1000000
            observer.observe(left, left.step(('arrive', 'A')))
            right.step(('arrive', 'A'))
            self.assertEqual(left.snapshot(), right.snapshot())

    def test_equal_bits_do_not_erase_phase_or_owner(self):
        a = seed_periods({'A': [1, 1, 1]}, phases={'A': 0})
        b = seed_periods({'A': [1, 1, 1]}, phases={'A': 1})
        first, second = a.step(('arrive', 'A')), b.step(('arrive', 'A'))
        self.assertEqual(first.contacts, second.contacts)
        self.assertNotEqual(first.released, second.released)
        self.assertNotEqual(a.snapshot(), b.snapshot())

    def test_nested_rejection_does_not_partially_execute_prefix(self):
        world = seed_periods({'A': [1, 0, 1]})
        form = ReturnForm.discover(world, 'A/0')
        before = world.snapshot()
        with self.assertRaises(ValueError): form.apply_nested(world, 'A', boundaries=['A/2'])
        self.assertEqual(world.snapshot(), before)

    def test_two_and_three_periods_deliver_clock_marks_and_actual_replies(self):
        from physics.run_scale_closure import clock_experiment
        for three in (False, True):
            report = clock_experiment(three=three, count=2, audit_independent=True)
            clocks = report['clocks']
            self.assertTrue(clocks['completed'])
            self.assertEqual(clocks['pending'], 0)
            self.assertEqual(clocks['transmissions'][1]['own_return']-clocks['transmissions'][0]['own_return'], 2)
            for reading in clocks['readings']:
                self.assertEqual(reading['own_returns'], 2)
                for mark in ('begin', 'end'):
                    self.assertTrue(reading[mark]['reading']['outward_path'])
                    self.assertTrue(reading[mark]['reply_path'])
                    self.assertGreaterEqual(reading[mark]['received_at_reference_return'],
                                            clocks['transmissions'][mark=='end']['own_return'])
            self.assertGreater(report['independent_pairs_checked'], 0)

    def test_signal_requires_arrival_not_a_matching_global_counter(self):
        from physics.continuation_clocks import CausalComparison
        world = seed_periods({'A': [1, 0], 'C': [0, 1]})
        comparison = CausalComparison(world, 'C', ('A',), 2)
        for _ in range(30):
            comparison.observe(world, world.step(('arrive', 'C')))
        self.assertEqual(comparison.sent, {'begin': 1, 'end': 3})
        self.assertFalse(comparison.completed)
        self.assertFalse(comparison.received)
        self.assertEqual(len(comparison.pending), 2)

    def test_an_actual_received_participation_owns_the_return(self):
        world=seed_periods({'A':[1,0], 'B':[0,1], 'C':[1]},
                          mutual=(MutualReturn('AC','A/0','C/0'),))
        event=world.step(('arrive','A'))
        self.assertTrue(world.passages['A'].held)
        self.assertEqual(world.passages['A'].resident,event.released[0])
        self.assertEqual(world.receipts['AC','A/0'],'A')
        with self.assertRaises(ValueError):world.step(('mutual','AC'))
        world.step(('arrive','C'))
        world.step(('mutual','AC'))
        self.assertFalse(world.receipts)
        world.validate()
        self.assertEqual(world.inventory(),world.initial_inventory)

    def test_later_arrival_does_not_erase_an_unfinished_departure(self):
        from physics.continuation_core import ContinuationSystem, Participation, Passage, Participant
        world=ContinuationSystem(
            {'x':Participation(Participant('rx',0),'y'), 'y':Participation(Participant('ry',1),'x'),
             'z':Participation(Participant('rz',0),'z')},
            {'first':Passage(Participant('first',1),'x'), 'later':Passage(Participant('later',0),'x'),
             'other':Passage(Participant('other',1),'z')},
            (MutualReturn('xz','x','z'),),incoming={'x':['first','later'],'y':[],'z':['other']})
        world.step(('arrive','first'))
        held=deepcopy(world.passages['first'])
        # Different end names do not make these arrivals independent:
        # completing xz must resume its held departure before another arrival x.
        later, other=('arrive','later'),('arrive','other')
        self.assertFalse(world.footprint(later).isdisjoint(world.footprint(other)))
        completed=deepcopy(world)
        completed.step(other)
        self.assertNotIn(later,completed.enabled())
        world.step(('arrive','later'))
        self.assertEqual(world.passages['first'],held)
        self.assertEqual(world.receipts['xz','x'],'first')
        world.step(('arrive','other'))
        world.step(('mutual','xz'))
        world.validate()
        self.assertEqual(world.inventory(),world.initial_inventory)

    def test_full_clock_returns_agree_for_different_enabled_orders(self):
        from physics.run_scale_closure import clock_experiment
        for three in (False,True):
            for order in ('fifo','reverse','random'):
                report=clock_experiment(three=three,count=2,order=order)
                self.assertTrue(report['clocks']['completed'])
                self.assertEqual({r['own_returns'] for r in report['clocks']['readings']},{2})

    def test_reachable_backlogs_preserve_owned_returns_and_independence(self):
        from physics.continuation_core import ContinuationSystem, Participation, Passage, Participant
        initial=ContinuationSystem(
            {'x':Participation(Participant('rx',0),'y'), 'y':Participation(Participant('ry',1),'x'),
             'z':Participation(Participant('rz',0),'z')},
            {'first':Passage(Participant('first',1),'x'), 'later':Passage(Participant('later',0),'x'),
             'other':Passage(Participant('other',1),'z')},
            (MutualReturn('xz','x','z',True),),incoming={'x':['first','later'],'y':[],'z':['other']})
        frontier,seen=deque([(initial,0)]),{initial.snapshot()}
        independent=0
        while frontier:
            world,depth=frontier.popleft()
            enabled=world.enabled()
            for index,a in enumerate(enabled):
                for b in enabled[index+1:]:
                    if world.footprint(a).isdisjoint(world.footprint(b)):
                        left,right=deepcopy(world),deepcopy(world)
                        first,second=left.step(a),right.step(b)
                        self.assertEqual(left.step(b),second)
                        self.assertEqual(right.step(a),first)
                        self.assertEqual(left.snapshot(),right.snapshot())
                        independent+=1
            if depth==24:continue
            for action in enabled:
                after=deepcopy(world)
                after.step(action)
                after.validate()
                self.assertEqual(after.inventory(),initial.initial_inventory)
                if after.snapshot() not in seen:
                    seen.add(after.snapshot())
                    frontier.append((after,depth+1))
        self.assertEqual((len(seen),independent),(831,144))

    def test_renaming_participations_does_not_change_event(self):
        from physics.continuation_core import ContinuationSystem, Participation, Passage
        world = seed_periods({'A': [1,0], 'B': [0,1]},
            mutual=(MutualReturn('AB','A/0','B/0',True),))
        names = dict(zip(world.participations, reversed(tuple(world.participations))))
        renamed = ContinuationSystem({names[s]: Participation(p.resident,names[p.following])
                                       for s,p in world.participations.items()},
                    {n:Passage(p.resident,names[p.reached]) for n,p in world.passages.items()},
                    tuple(MutualReturn(m.identity,names[m.left_seam],names[m.right_seam],m.retained)
                          for m in world.mutual.values()))
        for _ in range(80):
            action=world.enabled()[0]
            a,b=world.step(action),renamed.step(action)
            self.assertEqual(a.arrived,b.arrived)
            self.assertEqual(a.released,b.released)
            self.assertEqual(tuple(names[s] for s in a.sites),b.sites)
            self.assertEqual(tuple(names[s] for s in a.after),b.after)


if __name__ == '__main__': unittest.main()
