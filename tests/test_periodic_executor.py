"""Important local contracts, independent of the macroscopic comparisons."""
from collections import deque
from itertools import permutations
import unittest

from physics.period_body import Body, ContactCycle, RETURN_WORD, isolated_returns
from physics.return_geometry import contact_return_orbit, growth_observation
from physics.return_particles import RadialReturnParticles as ReturnParticles
from physics.seam_returns import relocate_seam
from physics.period_fabric import PeriodFabric, relay_word
from physics.return_geometry import PortPeriods, returned_flux
from physics.causal_ports import CausalPorts
from physics.native_ports import NativePorts
from physics.return_work import counted_work, inventory
from physics.collective_period import CollectivePeriod,external_word
from collections import Counter
from fractions import Fraction


class PeriodicExecutor(unittest.TestCase):
    def test_moving_parent_has_same_causal_result_for_independent_orders(self):
        from physics.collective_experiment import collective_experiment
        from physics.run_contact_gravity import causal_observation
        baseline=None
        for order,folded in [('fifo',True),('fifo',False),('reverse',True),('random',True)]:
            outcome=collective_experiment(order=order,folded=folded)
            self.assertTrue(all(outcome['checks'].values()),outcome['checks'])
            observation=causal_observation(outcome['result'])
            if baseline is None:baseline=observation
            self.assertEqual(observation,baseline)

    def test_unequal_child_widths_do_not_exchange_work_at_phase_mismatch(self):
        from collections import defaultdict
        graph=contact_return_orbit(3)
        world=ReturnParticles(graph,{'A':0,'B':1,'C':2},field=False,
            cores={'A':4,'B':12},phases={'B':2})
        a,b=world.bodies['A'],world.bodies['B']
        for i in range(2):a.retain((1,0),'prepared',('A',i))
        for i in range(3):b.retain((0,1),'prepared',('B',i))
        before=[tuple(body.open_steps) for body in (a,b)]
        world._meet(0,a,b,defaultdict(list))
        self.assertEqual(world.meetings[-1]['outcome'],'distinct_return_rates_pass')
        self.assertEqual(before,[tuple(body.open_steps) for body in (a,b)])

    def test_parent_keeps_translation_and_internal_opposed_continuations(self):
        a,b=Body.make('A',8),Body.make('B',8)
        for i in range(3):a.retain((1,0),'incident',('A',i))
        b.retain((0,1),'incident',('B',0))
        identities=[tuple(body.open_steps) for body in (a,b)]
        parent=CollectivePeriod((a,b))
        reading=parent.energy_reading()
        self.assertEqual(reading['retained_work'],'5/8')
        self.assertEqual(reading['translation_work'],'1/8')
        self.assertEqual(reading['internal_work'],'1/2')
        for _ in range(16):
            parent.receive(a,'half');parent.receive(b,'half')
        self.assertEqual(list(parent.pending),[(1,0)])
        self.assertEqual(identities,[tuple(body.open_steps) for body in (a,b)])

    def test_parent_requires_every_child_and_keeps_extra_receipts(self):
        a,b,c=(Body.make(name,2) for name in ('A','B','C'))
        parent=CollectivePeriod((a,b))
        parent.receive(a,'half');parent.receive(a,'return')
        parent.receive(b,'half')
        self.assertEqual(len(parent.receipts['A']),1)
        parent.pending.append((1,0))
        larger=CollectivePeriod((a,b,c),(parent,))
        self.assertIs(larger.predecessors[0],parent)
        self.assertEqual(list(larger.predecessors[0].pending),[(1,0)])

    def test_arbitrary_child_work_has_positive_exact_relative_part(self):
        for sizes in [(1,3),(4,12),(1,2,7)]:
            bodies=[Body.make(str(i),mass) for i,mass in enumerate(sizes)]
            for i,body in enumerate(bodies):
                for j in range(i+1):body.retain((i,(i+1)%4),'word',(i,j))
            result=CollectivePeriod(bodies).energy_reading()
            self.assertTrue(result['decomposition_exact'])
            self.assertGreaterEqual(Fraction(result['internal_work']),0)

    def test_native_enabled_returns_keep_exact_carriers_and_fifos(self):
        graph=contact_return_orbit(3)
        detailed=CausalPorts(graph)
        native=NativePorts(graph,[0])
        programs=[deque(['send','wait','wait','send']) for _ in range(2)]
        def callback(index):
            def exchange(at,incoming):
                outgoing={}
                if at==0 and programs[index]:
                    if programs[index].popleft()=='send':outgoing[graph.neighbors[0][0]]=['outward']
                for previous,message in incoming:
                    if message=='outward':outgoing.setdefault(previous,[]).append('returned')
                return outgoing,bool(at==0 and programs[index]),False
            return exchange
        first,second=callback(0),callback(1)
        for action in range(1200):
            a=detailed.act(lambda at,incoming:first(at,incoming)[0])
            b=native.act(second)
            self.assertEqual(a,b)
            if action%31==0:
                state=native.snapshot()
                self.assertEqual(detailed.residents,state['residents'])
                self.assertEqual(detailed.channels,state['channels'])
                self.assertEqual(list(detailed.ready),state['ready'])
                self.assertEqual(detailed.observed_returns,state['observed_returns'])

    def test_counted_work_uses_both_actual_half_returns(self):
        words=[Counter(),Counter({(0,1):3}),Counter({(1,0):2,(2,3):1}),
               Counter({(0,1):1,(1,2):1,(2,0):1})]
        for before in words:
            for after in words:
                literal=counted_work(before,after,folded=False)
                self.assertEqual(literal,counted_work(before,after))
                p0,p1=inventory(before),inventory(after)
                self.assertEqual(literal,sum(b*b-a*a for a,b in zip(p0,p1)))

    def test_halfway_does_not_repeat_after_a_foreign_hold(self):
        body=Body.make('held')
        self.assertEqual([body.advance() for _ in range(4)], [None,None,None,'half'])
        body.hold('foreign')
        self.assertEqual([body.advance() for _ in range(2)],[None,None])
        self.assertEqual([body.advance() for _ in range(4)],[None,None,None,'return'])
    def test_branched_words_partition_tags_and_keep_residual_phase(self):
        graph=contact_return_orbit(3)
        for amount in (0,1,11,12,13,127):
            one=PortPeriods(graph,5)
            many=PortPeriods(graph,5)
            tags=[('participant',i) for i in range(amount)]
            self.assertEqual(one.distribute(0,tags,folded=False),many.distribute(0,tags))
            self.assertEqual(one.words,many.words)
            literal=relay_word('resident',tags,folded=False)
            folded=relay_word('resident',tags)
            self.assertEqual(literal,folded)
            self.assertEqual([*folded[1],folded[0]],['resident',*tags])

    def test_full_fabric_returns_restore_all_participants(self):
        graph=contact_return_orbit(4)
        literal=PeriodFabric(graph).returned(1024,folded=False)
        folded=PeriodFabric(graph).returned(1024)
        for key in literal.keys()-{'evaluated_handoffs'}:
            self.assertEqual(literal[key],folded[key],key)
        self.assertTrue(folded['source_closed'])
        self.assertEqual(folded['cut_net_crossings'],[1024]*4)
        sequential=returned_flux(graph,1024)
        for key in ('mean_holding','mean_neighbor_difference','mean_flux'):
            self.assertEqual(sequential[key],folded[key],key)
        self.assertLess(folded['evaluated_handoffs'],literal['evaluated_handoffs'])

    def test_offset_source_has_local_arrivals_and_tagged_return(self):
        graph=contact_return_orbit(4)
        result=PeriodFabric(graph).returned(127,source=graph.locate((2,-2,0,0)))
        self.assertTrue(result['source_closed'])
        self.assertTrue(result['first_arrivals_respect_contacts'])
        self.assertEqual(result['cut_net_crossings'],[0,0,127,127])

    def test_opening_a_pair_transfers_its_actual_participants(self):
        graph=contact_return_orbit(3)
        world=ReturnParticles(graph,{'A':graph.locate((-1,1,0,0)),
                                    'B':graph.locate((1,-1,0,0)),
                                    'C':graph.locate((0,0,-2,2))},
                             reference_returns=40,field_carriers=24,cores={'A':8,'B':8,'C':8})
        seen=set()
        for action in range(100000):
            world.advance()
            if action%113==0:
                balance=world.participation_balance()
                self.assertTrue(balance['identities_conserved'])
                self.assertEqual(balance['total'],144)
                self.assertEqual(balance['directed_charge'],[0]*4)
                seen.update(k for k,v in balance['by_ownership'].items() if v)
            if world.reader.complete:
                break
        self.assertTrue(world.reader.complete)
        self.assertTrue({'body_directed','outgoing','source_waiting','mediator_held'}<=seen)
    def test_tagged_seam_and_entire_future_survive(self):
        for length in range(2,65):
            result=relocate_seam(length)
            self.assertEqual(result['residents'][length],0)
            self.assertEqual(result['continuation'][0],0)

    def test_every_phase_is_a_full_tagged_return(self):
        for phase in range(8):
            body=Body.make('A',cores=3,phase=phase)
            state=body.state()
            flags=[body.advance() for _ in RETURN_WORD]
            self.assertEqual(flags,[None]*3+['half']+[None]*3+['return'])
            self.assertEqual(body.state(),state)

    def test_rebinding_preserves_interrupted_child_and_order(self):
        literal=Body.make('A',cores=7,phase=2)
        folded=Body.make('A',cores=7,phase=2,folded=True)
        for step in range(100):
            if step in (3,4,23,91):
                literal.hold(('foreign',step))
                folded.hold(('foreign',step))
            self.assertEqual(literal.advance(),folded.advance())
            self.assertEqual(literal.state(),folded.state())

    def test_subthreshold_residue_and_inertial_persistence(self):
        for mass in (1,2,3,7,16):
            body=Body.make('A',cores=mass)
            body.retain((0,1),'same impact')
            hops=0
            for returns in range(1,101):
                hops+=body.transport_half() is not None
                hops+=body.transport_half() is not None
                remainder=(-list(body.motion_gate[0,1]).index(body.gate_seam))%(2*mass)
                self.assertEqual(2*mass*hops+remainder,2*returns)
                self.assertEqual(body.open_steps[0].origin,'same impact')

    def test_opposed_returns_keep_both_identities_for_radiation(self):
        body=Body.make('A')
        body.retain((0,1),'first')
        closed=body.retain((1,0),'second')
        self.assertFalse(body.open_steps)
        self.assertEqual([x.origin for x in closed],['first','second'])

    def test_growth_is_counted_from_conservative_contacts(self):
        graph=contact_return_orbit(5)
        observation=growth_observation(graph)
        self.assertEqual(observation['growth_degree'],3)
        self.assertEqual(observation['shells'],[1,12,42,92,162,252])
        for at,neighbors in enumerate(graph.neighbors):
            for other in neighbors:
                port=graph.port(at,other)
                self.assertEqual(graph.through(at,port),other)
                self.assertEqual(sum(graph.addresses[other]),0)

    def test_body_is_located_once_through_each_transport(self):
        graph=contact_return_orbit(3)
        world=ReturnParticles(graph,{'A':0,'C':graph.locate((0,0,-2,2))},field=False,
                              cores={'A':2},reference_returns=3)
        world.bodies['A'].retain((0,1),'prepared open return')
        for _ in range(5000):
            world.advance()
            if world.movements:
                self.assertTrue(world.inventory_conserved())
        self.assertTrue(world.movements)

    def test_private_full_return_fold_does_not_erase_an_encounter(self):
        body=Body.make('A',cores=2)
        self.assertEqual(isolated_returns(body,31)['state'],isolated_returns(body,31,folded=True)['state'])
        body.hold('unreturned foreign continuation')
        with self.assertRaises(ValueError):
            isolated_returns(body,31,folded=True)


if __name__=='__main__':
    unittest.main()
