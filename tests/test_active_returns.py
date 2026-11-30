"""Owned formation, causal child completion, intrinsic clocks and exact folding."""
from copy import deepcopy
from dataclasses import replace
from itertools import permutations, product
from math import factorial
import unittest

from physics.active_returns import ActivePeriod, Atom, Contact, Exchange, Returned, Resumed, encounter, open_period
from physics.active_return_forms import advance, descendants, learn_returns, reach_return, retain_return
from physics.active_return_clocks import ActiveClockComparison
from physics.active_return_experiments import PORTS, clock_experiment, formation_experiment, phase_experiment


def contacts(events):
    return tuple(e for e in events if isinstance(e, Exchange))


class ActiveReturns(unittest.TestCase):
    def test_finite_oriented_permutations_restore_original_owned_state(self):
        # Exhaustive for one, two and three participations, both continuation
        # permutations, every binary inventory, and every initial entry.
        cases = 0
        for size in range(1,4):
            maps = tuple(permutations(range(size)))
            for ports in product(maps,repeat=2):
                for bits in product((0,1),repeat=size+1):
                    for entry in range(size):
                        period = open_period('P',bits,ports,reached=entry)
                        original, inventory = period.physical(), period.inventory()
                        events = reach_return(period,limit=size*factorial(size+1))
                        self.assertEqual(period.physical(),original)
                        self.assertEqual(period.inventory(),inventory)
                        self.assertIsInstance(events[-1],Returned)
                        period.validate()
                        cases += 1
        self.assertEqual(cases,1796)

    def test_side_erasure_changes_reached_path_and_return(self):
        oriented = open_period('P',(1,0,1),PORTS)
        erased = open_period('P',(0,0,0),PORTS)
        first,second = contacts(reach_return(oriented)),contacts(reach_return(erased))
        self.assertEqual((len(first),len(second)),(4,6))
        self.assertNotEqual([(e.participation,e.following) for e in first],
                            [(e.participation,e.following) for e in second])

    def test_complementing_sides_and_ports_preserves_exchange_organization(self):
        for bits in product((0,1),repeat=3):
            left = open_period('P',bits,PORTS)
            right = open_period('P',tuple(1-b for b in bits),tuple(reversed(PORTS)))
            for _ in range(25):
                a,b = contacts(left.step())[0],contacts(right.step())[0]
                self.assertEqual((a.arrived,a.displaced,a.following), (b.arrived,b.displaced,b.following))
                self.assertEqual((a.incoming_side,a.outgoing_side),(1-b.incoming_side,1-b.outgoing_side))

    def test_unused_participation_is_not_declared_part_of_formed_whole(self):
        period = open_period('P',(1,1,1),PORTS)
        returned = reach_return(period)[-1]
        self.assertFalse(returned.full_participation)
        self.assertFalse(returned.first_formation)
        self.assertFalse(period.formed)
        with self.assertRaisesRegex(RuntimeError,'Not every'):
            learn_returns(period,limit=12)

    def test_whole_return_permits_next_scale_and_preserves_constituents(self):
        report = formation_experiment()
        self.assertEqual((report['pair_contacts'],report['whole_contacts']),(12,18))
        self.assertTrue(report['pair_restored'] and report['whole_restored'])
        self.assertTrue(report['pair_inventory_conserved'] and report['whole_inventory_conserved'])
        self.assertEqual(report['first_return_owners'],['C','B','A',('return','q'),('return','r')])
        self.assertTrue(report['detailed_equals_folded'])
        self.assertEqual(report['folded_driver_calls'],1)

    def test_parent_retains_both_exits_until_actual_child_returns(self):
        a = open_period('A',(1,0,1),PORTS)
        a.step()  # Open child exposes the opposite boundary until it returns.
        c = open_period('C',(0,1,0),PORTS)
        b = open_period('B',(1,0,1),PORTS)
        parent = ActivePeriod('P',c,{'left':Contact(a,('right','left')),
                                    'right':Contact(b,('left','right'))},'left')
        event = parent.step()[0]
        self.assertEqual(event.outgoing_side,0)
        self.assertIsNone(event.following)
        self.assertEqual(parent.departure.continuations,('right','left'))
        self.assertEqual(parent.reached,'left')
        for _ in range(2):
            self.assertFalse(any(isinstance(e,Resumed) for e in parent.step()))
            self.assertEqual(parent.reached,'left')
        events = parent.step()
        self.assertEqual([e.side for e in events if isinstance(e,Returned)],[1])
        self.assertEqual(parent.reached,'left')
        self.assertIsNone(parent.departure)

    def test_partial_child_return_does_not_trap_parent_in_old_phase(self):
        cases = phase_experiment()
        self.assertEqual([r['first_return_contacts'] for r in cases],[24,23,22])
        self.assertEqual([r['next_return_contacts'] for r in cases],[24,24,24])
        self.assertTrue(all(r['repeatable_boundary'] for r in cases))

    def test_foreign_child_receipt_cannot_release_held_participant(self):
        a = open_period('A',(1,0,1),PORTS)
        b = open_period('B',(0,1,0),PORTS)
        foreign = reach_return(open_period('C',(0,1,0),PORTS))[-1]
        parent = encounter('AB',a,b)
        parent.step()
        original = parent.physical()
        with self.assertRaisesRegex(ValueError,'foreign'):
            parent._resume(foreign)
        self.assertEqual(original,parent.physical())

    def test_diagnostic_formation_flags_do_not_choose_any_transition(self):
        left = encounter('AB',open_period('A',(1,0,1),PORTS),open_period('B',(0,1,0),PORTS))
        right = deepcopy(left)
        for index in range(100):
            for p in descendants(left): p.formed = index%2==0
            first,second = left.step(),right.step()
            strip = lambda events: tuple(replace(e,first_formation=False) if isinstance(e,Returned) else e for e in events)
            self.assertEqual(strip(first),strip(second))
            self.assertEqual(left.physical(),right.physical())

    def test_folding_is_learned_from_actual_parent_allowed_contacts(self):
        period = encounter('AB',open_period('A',(1,0,1),PORTS),open_period('B',(0,1,0),PORTS))
        forms = learn_returns(period)
        self.assertEqual(set(forms),{'A','B','AB'})
        for p in descendants(period):
            self.assertTrue(forms[p.identity].applicable(p))
        self.assertEqual(len(contacts(forms['AB'].events)),12)

    def test_exposed_constituent_prevents_enclosing_fold(self):
        whole = encounter('ABC',encounter('AB',open_period('A',(1,0,1),PORTS),
                                         open_period('B',(0,1,0),PORTS)),
                          open_period('C',(1,0,1),PORTS))
        forms = learn_returns(whole)
        detailed = deepcopy(whole)
        trace,raw,calls = [],[],0
        while not any(isinstance(e,Returned) and e.owner=='ABC' for e in trace):
            trace.extend(advance(whole,forms,exposed={'A'}));calls+=1
        raw = reach_return(detailed)
        self.assertEqual(tuple(trace),raw)
        self.assertEqual(whole.physical(),detailed.physical())
        self.assertGreater(calls,4)
        self.assertFalse(forms['AB'].applicable(next(p for p in descendants(whole) if p.identity=='AB'),{'A'}))

    def test_open_phase_and_changed_program_invalidate_retained_action(self):
        period = open_period('P',(1,0,1),PORTS)
        form = retain_return(period)
        before = period.physical()
        period.step()
        with self.assertRaises(ValueError): form.apply(period)
        reach_return(period)
        self.assertEqual(period.physical(),before)
        period.contacts['P/0'].continuations = ('P/0','P/1')
        self.assertFalse(form.applicable(period))

    def test_retained_boundary_does_not_alias_mutable_continuations(self):
        period = open_period('P',(1,0,1),PORTS)
        for contact in period.contacts.values():
            contact.continuations = list(contact.continuations)
        form = retain_return(period)
        before = form.boundary
        period.contacts['P/0'].continuations[0] = 'P/0'
        self.assertFalse(form.applicable(period))
        self.assertEqual(form.boundary,before)

    def test_receipts_complete_in_one_pair_and_triple_history(self):
        for three in (False,True):
            raw,state,_ = clock_experiment(three=three,count=4)
            folded,fast,_ = clock_experiment(three=three,count=4,folded=True)
            self.assertEqual(raw['exact_events'],folded['exact_events'])
            self.assertEqual(raw['clocks'],folded['clocks'])
            self.assertEqual(state,fast)
            self.assertLess(folded['driver_calls'],raw['driver_calls'])
            self.assertTrue(raw['participants_conserved'])
            self.assertTrue(raw['clocks']['completed'])
            self.assertEqual(raw['clocks']['pending'],0)
            self.assertEqual([t['own_return'] for t in raw['clocks']['transmissions']],[1,5])
            for r in raw['clocks']['readings']:
                self.assertEqual(r['own_returns'],4)
                for name in ('begin','end'):
                    receipt = r[name]
                    outward = receipt['reading']['outward_path']
                    reply = receipt['reply_path']
                    self.assertEqual(outward[0]['arrived'],'C')
                    self.assertEqual(outward[-1]['displaced'],r['period'])
                    self.assertEqual(reply[0]['arrived'],r['period'])
                    self.assertEqual(reply[-1]['displaced'],'C')
                    self.assertLess(outward[-1]['event'],reply[0]['event'])
                    for path in (outward,reply):
                        for a,b in zip(path,path[1:]):
                            self.assertEqual(a['displaced'],b['arrived'])
            self.assertGreater(raw['relocations']['A'],0)
            self.assertTrue(any(e['arrived']=='A' and e['displaced']=='B' for e in raw['encounters']))

    def test_readout_counter_alone_cannot_deliver_a_signal(self):
        reference = open_period('C',(0,1,0),PORTS)
        observer = ActiveClockComparison('C',('A',),3)
        for _ in range(24): observer.observe(reference.step())
        self.assertEqual(observer.sent,{'begin':1,'end':4})
        self.assertFalse(observer.completed)
        self.assertEqual(observer.received,{})
        self.assertEqual(len(observer.pending),2)

    def test_duplicate_whole_identity_and_recursive_ownership_are_rejected(self):
        a = open_period('same',(1,0,1),PORTS)
        b = open_period('B',(0,1,0),PORTS)
        with self.assertRaisesRegex(ValueError,'two owners'):
            encounter('same',a,b)
        parent = encounter('parent',a,b)
        parent.contacts['parent/meeting'].resident = parent
        with self.assertRaisesRegex(ValueError,'two owners'):
            parent.validate()

    def test_independent_organizations_have_no_scheduler_state(self):
        a = encounter('AB',open_period('A',(1,0,1),PORTS),open_period('B',(0,1,0),PORTS))
        b = open_period('C',(0,1,0),PORTS)
        other_a,other_b = deepcopy(a),deepcopy(b)
        ea,eb = a.step(),b.step()
        self.assertEqual(other_b.step(),eb)
        self.assertEqual(other_a.step(),ea)
        self.assertEqual((a.physical(),b.physical()),(other_a.physical(),other_b.physical()))


if __name__=='__main__': unittest.main()
