import unittest
from fractions import Fraction

from physics.energy_period import EnergyPeriod,ReturnUnit,capture
from physics.energy_observer import reading,encounter
from physics.energy_network import EnergyNetwork


def world(*,order='fifo',native=True,folded=True):
    periods={n:EnergyPeriod.make(n,a,b) for n,a,b in [('A',2,2),('D',3,1),('C',2,2)]}
    return EnergyNetwork(periods,{'A':0,'D':-6,'C':-12},window=4,radius=120,
        programs={'D':[('A',1,2)]},order=order,native=native,folded=folded)


class EnergyReturns(unittest.TestCase):
    def test_exact_internal_return_and_folding(self):
        literal=EnergyPeriod.make('A',4,1);folded=EnergyPeriod.make('A',4,1)
        original=literal.state();direction=0
        for position in range(5):
            step,closed=literal.advance()
            self.assertEqual((step,closed),folded.advance(folded=True))
            self.assertEqual(literal.state(),folded.state())
            self.assertEqual(closed,position==4)
            direction+=step
        self.assertEqual(original,literal.state())
        self.assertEqual(direction,3)

    def test_unfinished_internal_encounter_cannot_be_folded(self):
        unit=ReturnUnit.make('X',0,1)
        unit.cycle.hold(('incoming','owned'))
        with self.assertRaises(ValueError):unit.returned(folded=True)

    def test_duplicate_owner_cannot_enter_twice(self):
        body=EnergyPeriod.make('A',2,2)
        with self.assertRaises(ValueError):body.admit([body.units[0]])
        arrival=ReturnUnit.make('S',0,1)
        with self.assertRaises(ValueError):body.admit([arrival,arrival])
        body.admit([arrival])
        with self.assertRaises(ValueError):body.admit([arrival])

    def test_rebinding_keeps_the_actual_links_and_units(self):
        body=EnergyPeriod.make('A',12,12)
        source=EnergyPeriod.make('S',8,2)
        owners={u.identity for u in body.units+source.units}
        links={id(link):link.identity for link in body.links}
        incoming=source.emit(1,6);before=reading(body)
        body.admit(incoming);outgoing=body.scatter(1)
        result=encounter(before,reading(body),incoming,outgoing)
        self.assertEqual((len(body.positive),len(body.negative),len(outgoing)),(18,8,4))
        self.assertEqual({id(link):link.identity for link in body.links},links)
        self.assertEqual({u.identity for u in body.units+source.units+outgoing},owners)
        self.assertTrue(all(result[k] for k in ['energy_balance','momentum_balance',
            'work_agrees_with_transfer','retained_mutual_return']))
        self.assertEqual(result['counted_work'],'2')

    def test_incompatible_incidence_keeps_arrival_pending(self):
        body=EnergyPeriod.make('A',12,12)
        arrival=ReturnUnit.make('external',0,1)
        body.admit([arrival]);before=body.state()
        self.assertIsNone(body.scatter(1))
        self.assertEqual(before,body.state())

    def test_rebinding_waits_for_the_actual_seam(self):
        body=EnergyPeriod.make('A',2,2)
        body.advance();body.admit([ReturnUnit.make('S',j,1) for j in range(2)])
        self.assertIsNone(body.scatter(1))
        for _ in range(3):body.advance()
        self.assertEqual(len(body.scatter(1)),1)

    def test_emission_keeps_surviving_owned_links(self):
        body=EnergyPeriod.make('S',8,2)
        surviving=[link for link in body.links if link.owners[0] in (('S',6),('S',7))]
        outward=body.emit(1,6)
        self.assertEqual(body.links,surviving)
        self.assertEqual(len(outward),6)
        self.assertEqual(reading(body)['rest_energy'],4)

    def test_recoil_then_braking_closes_energy_and_momentum(self):
        body=EnergyPeriod.make('A',12,12);radiation=[];sources=[]
        initial=reading(body)
        for index,direction in enumerate((1,1,-1)):
            source=EnergyPeriod.make('S'+str(index),*( (8,2) if direction==1 else (2,8)))
            incoming=source.emit(direction,6);sources.append(source)
            before=reading(body);body.admit(incoming);outgoing=body.scatter(direction)
            result=encounter(before,reading(body),incoming,outgoing)
            self.assertTrue(result['work_agrees_with_transfer'])
            radiation.extend(outgoing)
        self.assertEqual(reading(body),initial)
        self.assertEqual(len(body.units)+sum(len(s.units) for s in sources)+len(radiation),54)
        self.assertEqual(sum(u.direction for u in radiation),6)

    def test_capture_and_actual_pair_radiation(self):
        left=EnergyPeriod.make('A',4,1);right=EnergyPeriod.make('B',1,4)
        before={u.identity for u in left.units+right.units}
        pair=(left.positive[0].identity,right.negative[0].identity)
        common,outgoing=capture(left,right,pair)
        self.assertEqual(reading(common)['rest_energy'],8)
        self.assertEqual(len(outgoing),2)
        self.assertEqual({u.identity for u in common.units+outgoing},before)
        self.assertEqual(sum(u.direction for u in outgoing),0)
        self.assertEqual((left.units,right.units),([],[]))
        initial=common.state()
        for _ in range(8):common.advance()
        self.assertEqual(common.state(),initial)

    def test_weak_recoil_inertial_mass_measured_from_exchange(self):
        for k in (1,2,4,8):
            n=k*(k+1);body=EnergyPeriod.make('A',n,n)
            incoming=[ReturnUnit.make('wave',i,1) for i in range(k+1)]
            body.admit(incoming);outgoing=body.scatter(1)
            self.assertEqual(len(outgoing),k)
            state=reading(body)
            momentum=state['momentum_units'];velocity=Fraction(state['velocity_over_transport'])
            self.assertEqual(Fraction(momentum)/velocity,2*n+1)
            self.assertEqual(Fraction(momentum**2,2*state['kinetic_energy']),Fraction(4*n+1,2))

    def test_causal_observation_independent_of_host_order_and_folding(self):
        cases=[world().run(),world(native=False,folded=False).run(),
               world(order='reverse',native=False).run(),world(order='random',native=False).run()]
        for result in cases:
            self.assertTrue(result['completed'])
            self.assertTrue(result['inventory']['identities_preserved'])
            self.assertTrue(result['inventory']['mediator_identities_preserved'])
            self.assertEqual(result['clocks'],cases[0]['clocks'])
            self.assertEqual(result['exchanges'],cases[0]['exchanges'])
        target=cases[0]['clocks'][0]
        self.assertEqual(target['radar_return_ratio'],'4/5')
        self.assertNotEqual(Fraction(target['own_returns'],target['reference_window']),Fraction(4,5))

    def test_reached_boundary_is_reported(self):
        periods={n:EnergyPeriod.make(n,a,b) for n,a,b in [('A',4,1),('C',2,2)]}
        result=EnergyNetwork(periods,{'A':0,'C':-4},window=4,radius=8).run()
        self.assertTrue(result['body_reached_boundary'])


if __name__=='__main__':unittest.main()
