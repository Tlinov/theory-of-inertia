from collections import Counter, defaultdict
from itertools import product
import unittest

from physics.contact_motion import turn_over, contact_ports
from physics.period_body import Body, OpenReturn, isolated_returns
from physics.return_weave import RadialWeave
from physics.return_particles import RadialReturnParticles as ReturnParticles, run
from physics.return_geometry import contact_return_orbit


def place_strike(rings):
    """Independent settled reference from circle/calc/place.maude."""
    if not rings:
        return (), True
    head, tail = rings[0], rings[1:]
    if head == '00':
        after, emitted = place_strike(tail)
        return ('11',) + after, emitted
    return (('00',) + tail, False) if '00' in tail else (rings, True)


def credit(i, port=(0, 1)):
    return OpenReturn(port, ('source', i), (('source', i), 0))


def settle(weave):
    events = []
    while weave.busy:
        events.append(weave.advance())
    return events


def impact_world(amount=2, *, folded=True, order='fifo', native=True, rings=('11', '00')):
    graph = contact_return_orbit(5)
    places = {n: graph.locate(p) for n,p in
              {'A': (0,0,0,0), 'B': (0,-2,2,0), 'C': (0,0,-4,4)}.items()}
    world = ReturnParticles(graph, places, reference_returns=16,
        cores={n:8 for n in places}, field=False,
        impacts={'B':[('A',(1,0))]*amount}, folded=folded, order=order, native=native,
        radial_rings={n:rings for n in places})
    return graph, world


class RadialReturns(unittest.TestCase):
    def test_fraction_bar_is_an_oriented_four_cycle(self):
        cycle = ('10','00','01','11')
        for i,c in enumerate(cycle):
            self.assertEqual(turn_over(c),cycle[(i+1)%4])
            self.assertEqual(turn_over(turn_over(turn_over(turn_over(c)))), c)

    def test_actual_internal_word_has_closed_inventory_walk(self):
        for phase in range(8):
            body=Body.make('A',phase=phase)
            ports=contact_ports(body.cores[0].signature())
            self.assertEqual(len(ports),4)
            self.assertEqual(Counter(a for a,b in ports),Counter(b for a,b in ports))

    def test_every_microturn_refines_the_settled_place_rule(self):
        for width in range(1,6):
            for start in product(('11','00'), repeat=width):
                weave=RadialWeave(start)
                expected=start
                owned=[]
                for i in range(1 << width):
                    unit=credit(i); owned.append(unit); weave.admit(unit)
                    expected,emit=place_strike(expected)
                    events=[]
                    while weave.busy:
                        event=weave.advance();events.append(event)
                        self.assertEqual(turn_over(event.before), event.after)
                        self.assertEqual(Counter(c.participant for c in weave.inventory()+event.emitted),
                                         Counter(c.participant for c in owned))
                    self.assertEqual(tuple(weave.rings),expected)
                    self.assertEqual(bool(events[-1].emitted),emit)
                    if emit:
                        self.assertEqual(events[-1].emitted,tuple(owned))
                        owned=[]

    def test_first_front_changes_retention_without_open_transport(self):
        weave=RadialWeave();first=credit(0);weave.admit(first)
        events=settle(weave)
        self.assertEqual([(e.before,e.after) for e in events],[('11','10'),('10','00')])
        self.assertEqual(weave.inventory(),(first,))
        self.assertFalse(any(e.emitted for e in events))
        with self.assertRaises(ValueError):weave.advance()

    def test_upper_return_releases_exact_arrived_identities(self):
        weave=RadialWeave(('11','11','00'))
        units=[credit(i) for i in range(4)]
        for unit in units[:3]:
            weave.admit(unit)
            self.assertFalse(any(e.emitted for e in settle(weave)))
        weave.admit(units[-1]);events=settle(weave)
        self.assertEqual(events[-1].emitted,tuple(units))
        self.assertEqual(tuple(weave.rings),('11',)*3)
        self.assertEqual(weave.inventory(),())

    def test_same_arrival_does_not_duplicate_owner(self):
        weave=RadialWeave();weave.admit(credit(0))
        with self.assertRaises(ValueError):weave.admit(credit(0))
        settle(weave)
        with self.assertRaises(ValueError):weave.admit(credit(0))

    def test_new_arrival_keeps_in_progress_return(self):
        weave=RadialWeave();weave.admit(credit(0));weave.advance()
        weave.admit(credit(1))
        events=settle(weave)
        self.assertEqual(events[0].after,'00')
        self.assertEqual(events[-1].emitted,(credit(0),credit(1)))

    def test_retained_participant_is_a_required_part_of_the_own_return(self):
        body=Body.make('A');body.enable_radial_return()
        body.radial.admit(credit(0));settle(body.radial)
        before=body.state()
        for _ in range(8):self.assertNotEqual(body.advance(),'return')
        self.assertIsNotNone(body.radial.returning)
        self.assertEqual(body.advance(),'return')
        self.assertEqual(body.state(),before)
        detailed=isolated_returns(body,7)
        folded=isolated_returns(body,7,folded=True)
        self.assertEqual(detailed['literal_contacts'],63)
        self.assertEqual(detailed['state'],folded['state'])
        self.assertEqual(folded['executed_contacts'],0)

    def test_arrival_during_owned_circulation_waits_for_its_seam(self):
        weave=RadialWeave(('11','11','00'))
        for i in range(3):weave.admit(credit(i));settle(weave)
        weave.begin_return();self.assertFalse(weave.continue_return())
        weave.admit(credit(3))
        self.assertFalse(weave.busy)
        self.assertFalse(weave.continue_return())
        self.assertTrue(weave.continue_return())
        self.assertTrue(weave.busy)
        self.assertEqual(settle(weave)[-1].emitted,tuple(credit(i) for i in range(4)))

    def test_live_arrival_changes_L_with_no_fixed_rest_energy(self):
        _,world=impact_world(1)
        initial=world.bodies['A'].retention_reading()
        result=run(world)
        final=result['retention']['A']
        self.assertTrue(result['clocks']['completed'])
        self.assertTrue(result['participants_conserved'])
        self.assertEqual(result['directed_exchange_charge'],[0]*4)
        self.assertEqual(final['energy_units'],initial['energy_units']+1)
        self.assertGreater(final['retained_incidence'],initial['retained_incidence'])
        self.assertEqual(final['radial_participants'],1)
        self.assertEqual(final['open_momentum'],(0,)*4)
        self.assertFalse(result['movements'])

    def test_motion_released_by_actual_upper_return(self):
        _,world=impact_world(2)
        result=run(world)
        self.assertTrue(result['movements'])
        self.assertEqual(result['retention']['A']['radial_participants'],0)
        self.assertEqual(result['retention']['A']['open_momentum'],(2,-2,0,0))
        self.assertTrue(all(e['balance']['balance'] for e in result['radial_events']))
        self.assertEqual(result['directed_exchange_charge'],[0]*4)

    def test_detailed_folded_native_and_independent_orders_agree(self):
        results=[]
        for folded,order,native in ((False,'fifo',False),(True,'fifo',False),
                                    (True,'fifo',True),(True,'reverse',False),(True,'random',False)):
            _,world=impact_world(5,folded=folded,order=order,native=native)
            report=run(world)
            self.assertTrue(report['participants_conserved'])
            by_body={n:[e for e in report['radial_events'] if e['body']==n] for n in world.bodies}
            results.append((report['clocks'],report['retention'],by_body))
        self.assertTrue(all(r==results[0] for r in results[1:]))


if __name__=='__main__':unittest.main()
