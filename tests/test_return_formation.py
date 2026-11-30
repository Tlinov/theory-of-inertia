"""History selects actual composite ownership; no named pair is initialized."""
from copy import deepcopy
from dataclasses import replace
from itertools import product
import unittest

from physics.active_returns import Atom, Exchange, Returned, Resumed, open_period
from physics.active_return_forms import descendants
from physics.return_formation import ReturnFabric, Participation, Formed, MutualClosed, physical_event
from physics.return_formation_experiment import shared_world, execute, formation_experiment


def run_to_closed(world):
    for _ in range(1000):
        events=world.step()
        if any(isinstance(e,MutualClosed) for e in events): return events
    raise AssertionError('No owned mutual return')


class ReturnFormation(unittest.TestCase):
    def test_unmarked_network_discovers_pair_then_whole(self):
        world=shared_world()
        self.assertEqual({p.identity for p in world.roots()},{'A','B','C'})
        self.assertEqual(len(tuple(p for root in world.roots() for p in descendants(root))),3)
        report,_=execute(world)
        self.assertEqual([r['members'] for r in report['formations']], [('A','B'),(('return','q'),'C')])
        self.assertEqual([r['after_contacts'] for r in report['formations']],[24,60])
        self.assertEqual([r['observed_return_contacts'] for r in report['formations']],[12,18])
        self.assertEqual([r['confirms_previous'] for r in report['mutual_closures']],[False,True,False,True])
        self.assertTrue(report['whole_restored'] and report['participants_conserved'])

    def test_first_return_retains_confirmation_without_creating_a_whole(self):
        world=shared_world();events=run_to_closed(world)
        self.assertTrue(any(isinstance(e,MutualClosed) and not e.confirms_previous for e in events))
        self.assertFalse(any(isinstance(e,Formed) for e in events))
        self.assertIsNotNone(world.previous)
        self.assertEqual(world.carrier.identity,'A')
        self.assertEqual(world.participations['q'].resident.identity,'B')
        self.assertEqual(world.participations['q'].following,'r')
        before=world.physical()
        with self.assertRaisesRegex(ValueError,'second actual'):
            world._promote(world.previous)
        self.assertEqual(world.physical(),before)

    def test_partial_child_phase_does_not_confirm_an_older_word(self):
        report,_=execute(shared_world(phase=1))
        first,second,third=report['mutual_closures'][:3]
        self.assertFalse(first['restored'])
        self.assertEqual([first['after_contacts'],second['after_contacts'],third['after_contacts']],[11,23,35])
        self.assertFalse(second['confirms_previous'])
        self.assertTrue(third['confirms_previous'])
        self.assertEqual(report['formations'][0]['after_contacts'],35)

    def test_outside_period_is_preserved_until_actual_outward_admission(self):
        world=shared_world()
        c=world.participations['r'].resident
        before=c.physical();inventory=world.inventory()
        while True:
            events=world.step()
            self.assertEqual(c.physical(),before)
            self.assertEqual(world.inventory(),inventory)
            if any(isinstance(e,Formed) for e in events):break
        self.assertEqual(world.reached,'r')
        self.assertEqual(world.participations['r'].following,'r')
        event=world.step()[0]
        self.assertEqual((event.arrived,event.displaced),(('return','q'),'C'))
        self.assertEqual(world.departure.participant,'C')

    def test_unfinished_departure_cannot_be_absorbed(self):
        world=shared_world();run_to_closed(world)
        previous=world.previous;world.step()
        self.assertIsNotNone(world.departure)
        self.assertEqual(world.unreturned,{'q'})
        before=world.physical()
        with self.assertRaisesRegex(ValueError,'second actual'):
            world._promote(previous)
        self.assertEqual(world.physical(),before)
        self.assertEqual(world.previous,previous)

    def test_same_contact_bits_do_not_merge_different_return_owners(self):
        world=shared_world()
        # Prepare B and C with identical contact sides but distinct owners.
        outside=world.participations['r'].resident
        outside.carrier=replace(outside.carrier,side=0)
        outside.contacts['C/0'].resident=replace(outside.contacts['C/0'].resident,side=1)
        outside.contacts['C/1'].resident=replace(outside.contacts['C/1'].resident,side=0)
        run_to_closed(world);previous=world.previous
        inventory=world.inventory()
        # Conservative exterior intervention at the closed boundary.
        world.participations['q'].resident,world.participations['r'].resident=(
            world.participations['r'].resident,world.participations['q'].resident)
        events=run_to_closed(world)
        self.assertFalse(any(isinstance(e,Formed) for e in events))
        self.assertNotEqual(world.previous.members,previous.members)
        self.assertEqual(world.inventory(),inventory)

    def test_confirmation_requires_consecutive_unchanged_returns(self):
        world=shared_world();run_to_closed(world)
        world.participations['q'].resident.step()  # Actual intervening internal contact.
        changed=run_to_closed(world)
        self.assertFalse(any(isinstance(e,Formed) for e in changed))
        self.assertIsNone(world.previous)
        first=run_to_closed(world)
        self.assertFalse(any(isinstance(e,Formed) for e in first))
        second=run_to_closed(world)
        self.assertTrue(any(isinstance(e,Formed) for e in second))

    def test_new_period_acts_and_fold_preserves_every_causal_event(self):
        original=shared_world()
        raw,state=execute(deepcopy(original))
        folded,fast=execute(deepcopy(original),folded=True)
        self.assertEqual(raw['exact_events'],folded['exact_events'])
        self.assertEqual(state,fast)
        self.assertEqual((raw['formation_calls'],folded['formation_calls']),(60,38))
        self.assertEqual((raw['whole_return_calls'],folded['whole_return_calls']),(18,1))
        self.assertEqual(raw['first_return_owners'],['C','B','A',('return','q'),('return','r')])

    def test_exposed_part_prevents_enclosing_skips_during_formation(self):
        raw,state=execute(shared_world())
        folded,fast=execute(shared_world(),folded=True,exposed={'A'})
        self.assertEqual(raw['exact_events'],folded['exact_events'])
        self.assertEqual(state,fast)
        self.assertEqual(raw['total_calls'],folded['total_calls'])

    def test_names_storage_and_reached_neighbor_are_not_hidden_pair_selectors(self):
        report=formation_experiment()
        self.assertTrue(report['passed'])
        self.assertEqual(report['neighbor_control']['formations'][0]['members'],('A','C'))
        self.assertEqual(report['neighbor_control']['formations'][0]['observed_return_contacts'],10)
        self.assertEqual(report['renamed_control']['formations'][0]['members'],('left','middle'))

    def test_diagnostic_flags_do_not_control_formation(self):
        left,right=shared_world(),shared_world()
        first,second=[],[]
        for index in range(60):
            for root in left.roots():
                for period in descendants(root):period.formed=index%2==0
            a,b=left.step(),right.step()
            first.extend(physical_event(e) for e in a)
            second.extend(physical_event(e) for e in b)
            self.assertEqual(left.physical(),right.physical())
        self.assertEqual(first,second)

    def test_exchange_of_binary_view_preserves_formation(self):
        original=shared_world();changed=deepcopy(original)
        for root in changed.roots():
            root.carrier=replace(root.carrier,side=1-root.carrier.side)
            for contact in root.contacts.values():
                contact.resident=replace(contact.resident,side=1-contact.resident.side)
                contact.continuations=tuple(reversed(contact.continuations))
        first,_=execute(original);second,_=execute(changed)
        self.assertEqual(first['formations'],second['formations'])
        a=[e for e in first['exact_events'] if e['kind']=='Exchange']
        b=[e for e in second['exact_events'] if e['kind']=='Exchange']
        self.assertEqual([(e['arrived'],e['displaced']) for e in a],[(e['arrived'],e['displaced']) for e in b])
        self.assertEqual([(e['incoming_side'],e['outgoing_side']) for e in a],
                         [(1-e['incoming_side'],1-e['outgoing_side']) for e in b])

    def test_incomplete_inner_cycle_does_not_manufacture_a_whole(self):
        ports=((1,0),(0,1))
        a=open_period('A',(1,1,1),ports);b=open_period('B',(0,1,0),ports)
        world=ReturnFabric(a,{'q':Participation(b,'q')},'q')
        trace=[]
        for _ in range(40):trace.extend(world.step())
        self.assertTrue(any(isinstance(e,MutualClosed) for e in trace))
        self.assertFalse(any(isinstance(e,Formed) for e in trace))
        self.assertIsNone(world.previous)

    def test_actual_inner_widths_determine_composite_width(self):
        ports=((1,0),(0,1))
        for a,b,c in product(((1,0,1),(0,1,0),(0,1,1)),repeat=3):
            periods=[open_period(name,bits,ports) for name,bits in zip(('X','Y','Z'),(a,b,c))]
            widths=[]
            for p in deepcopy(periods):
                n=0
                while True:
                    events=p.step();n+=1
                    if any(isinstance(e,Returned) for e in events):break
                widths.append(n)
            world=ReturnFabric(periods[0],{'u':Participation(periods[1],'v'),'v':Participation(periods[2],'u')},'u')
            result,_=execute(world)
            self.assertEqual([r['observed_return_contacts'] for r in result['formations']],
                             [2+widths[0]+widths[1],4+sum(widths)])

    def test_boundary_identity_cannot_alias_a_real_return_owner(self):
        ports=((1,0),(0,1))
        for kind in ('meeting','return'):
            a=open_period('A',(1,0,1),ports)
            b=open_period((kind,'q'),(0,1,0),ports)
            with self.assertRaisesRegex(ValueError,'alias'):
                ReturnFabric(a,{'q':Participation(b,'q')},'q')

    def test_contraction_preserves_a_longer_outward_return(self):
        ports=((1,0),(0,1))
        bodies=[open_period(name,bits,ports) for name,bits in
                zip(('A','B','C','D'),((1,0,1),(0,1,0),(1,0,1),(0,1,0)))]
        world=ReturnFabric(bodies[0],{'q':Participation(bodies[1],'r'),
            'r':Participation(bodies[2],'s'),'s':Participation(bodies[3],'q')},'q')
        report,_=execute(world)
        self.assertEqual([r['observed_return_contacts'] for r in report['formations']],[12,18,26])
        self.assertEqual([r['following'] for r in report['formations']],['r','s',None])
        self.assertTrue(report['participants_conserved'] and report['whole_restored'])


if __name__=='__main__':unittest.main()
