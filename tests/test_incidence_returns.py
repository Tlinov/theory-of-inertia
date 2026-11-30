from collections import Counter
from copy import deepcopy
from itertools import permutations, product
import unittest

from physics.incidence_returns import Participation, IncidenceOrbit, ReturnDebt, incidence_roles
from physics.incidence_body import IncidenceBody
from physics.period_body import OpenReturn
from physics.spatial_energy import spatial_reading, endpoints


def held_body(loaded=False):
    body=IncidenceBody.make('A')
    body.enable_radial_return(('11','00') if loaded else ('11','11'))
    if loaded:
        for i,port in enumerate(((1,0),(0,1))):
            body.radial.admit(OpenReturn(port,'assembly',('assembly',i)))
            body.synchronize()
            while body.radial.busy:
                event=body.radial.advance()
                assert not body.accept_radial_release(event.emitted)
    return body


class IncidenceReturns(unittest.TestCase):
    def test_named_source_events_are_actual_completed_encounters(self):
        for cores in (1,2,3):
            a=IncidenceBody.make('A',cores=cores,folded=False)
            b=IncidenceBody.make('A',cores=cores,folded=True)
            events=[]; elapsed=0
            while True:
                event=a.advance(expose_closed_encounters=True)
                self.assertEqual(event,b.advance(expose_closed_encounters=True))
                self.assertEqual(a.last_closed_encounters,b.last_closed_encounters)
                events.extend(a.last_closed_encounters);elapsed+=1
                if event=='return':break
            n=len(a.base_word)
            self.assertEqual(elapsed,4*n)
            self.assertEqual(len(events),2*n*n)
            self.assertEqual(len(set(events)),len(events))

    def test_every_endpoint_incidence_is_an_actual_two_half_return(self):
        ports=list(permutations(range(4),2))
        for p,q in product(ports,repeat=2):
            roles=incidence_roles(p,q)
            self.assertEqual(len(roles),2-sum(a*b for a,b in zip(endpoints(p),endpoints(q))))
            orbit=IncidenceOrbit('caller',p,[Participation('resident',q)])
            for encounter in orbit.pending:
                before=(encounter.carrier,encounter.resident)
                encounter.advance()
                self.assertEqual((encounter.carrier,encounter.resident),before[::-1])
                self.assertFalse(encounter.returned)
                encounter.advance()
                self.assertEqual((encounter.carrier,encounter.resident),before)
                self.assertTrue(encounter.returned)

    def test_word_identities_rest_and_directional_additions(self):
        ports=list(permutations(range(4),2))
        words=[(p,q,r) for p,q,r in product(ports[:4],repeat=3)]
        words += [tuple(ports),((0,1),(1,0)),((0,1),(0,1))]
        for word in words:
            reading=spatial_reading(word)
            lengths=[]
            for p in ports:
                u=sum(len(incidence_roles(p,q)) for q in word)
                self.assertEqual(u,2*len(word)-sum(a*b for a,b in zip(endpoints(p),reading['momentum'])))
                self.assertEqual(len(incidence_roles(p,p)),0)
                for q in ports:self.assertEqual(len(incidence_roles(p,q))+len(incidence_roles(p,q[::-1])),4)
            for p in word:lengths.append(sum(len(incidence_roles(p,q)) for q in word))
            self.assertEqual(sum(lengths),2*reading['retained_incidence'])
            if reading['momentum']==(0,)*4:
                self.assertEqual(set(lengths),{2*len(word)})
                self.assertEqual(reading['retained_incidence'],len(word)**2)

    def test_capture_keeps_the_reached_half_and_appends_before_seam(self):
        orbit=IncidenceOrbit('p',(0,1),[Participation('q',(1,0))])
        orbit.advance_many(3)
        before=orbit.pending[0].state()
        prefix=tuple(e.state() for e in orbit.crossed)
        orbit.attach(Participation('new',(2,3)))
        self.assertEqual(orbit.pending[0].state(),before)
        self.assertEqual(tuple(e.state() for e in orbit.crossed),prefix)
        self.assertEqual(len(orbit.advance_many(100)),9)
        self.assertTrue(orbit.closed)

    def test_departure_transfers_unreturned_debt_and_never_forges_receipt(self):
        orbit=IncidenceOrbit('p',(0,1),[Participation('q',(1,0)),Participation('r',(2,3))])
        orbit.advance_many(3)
        debt=ReturnDebt('q',orbit.detach('q'))
        cut=orbit.state()
        self.assertIsNone(orbit.advance())
        self.assertEqual(orbit.state(),cut)
        self.assertFalse(debt.complete)
        trace=[]
        while not debt.complete:trace.append(debt.advance())
        self.assertEqual(len(trace),5)
        self.assertIsNone(orbit.advance())
        debt.acknowledge()
        orbit.advance_many(100)
        self.assertTrue(orbit.closed)
        orbit.restart()
        self.assertEqual({e.reached.owner for e in orbit.pending},{'r'})

    def test_every_fold_residue_and_interrupted_rebinding_matches(self):
        for cut in range(13):
            for budget in range(17):
                original=IncidenceOrbit('p',(0,1),[Participation('q',(1,0)),Participation('r',(2,3))])
                original.advance_many(cut)
                a,b=deepcopy(original),deepcopy(original)
                a.attach(Participation('new',(0,2)));b.attach(Participation('new',(0,2)))
                self.assertEqual(a.advance_many(budget),b.advance_many(budget,folded=True))
                self.assertEqual(a.state(),b.state())

    def test_same_pair_changes_return_and_transfer_by_the_same_four_encounters(self):
        for loaded,period,u in ((False,16,8),(True,24,12)):
            body=held_body(loaded)
            before=body.state()
            elapsed=0
            while True:
                elapsed+=1
                if body.advance()=='return':break
            self.assertEqual(elapsed,period)
            self.assertEqual(body.state(),before)
            body.radial.admit(OpenReturn((1,0),'probe',('probe',0)))
            body.synchronize()
            while body.radial.busy:
                event=body.radial.advance();self.assertFalse(body.accept_radial_release(event.emitted))
            self.assertEqual(next(iter(body.open_orbits.values())).reading()['incidences'],u)
            elapsed=0
            while True:
                elapsed+=1;body.advance()
                if body.transport_half() is not None:break
            self.assertEqual(elapsed,period)
            self.assertEqual(len(body.bound_steps),2 if loaded else 0)

    def test_diagnostic_edits_cannot_change_next_action(self):
        a=held_body(True);a.retain((1,0),'probe',('probe',0));b=deepcopy(a)
        b.orbit_passages={k:10**15 for k in b.open_orbits};b.orbit_closures={k:999 for k in b.open_orbits}
        for _ in range(60):
            self.assertEqual(a.advance(),b.advance())
            self.assertEqual(a.transport_half(),b.transport_half())
            self.assertEqual(a.state(),b.state())


if __name__=='__main__':unittest.main()

class LiveIncidenceReturns(unittest.TestCase):
    def test_named_source_preserves_the_literal_coupled_law(self):
        from checks.verify_compiled_returns import normalize
        from physics.return_geometry import contact_return_orbit
        from physics.return_particles import ReturnParticles
        graph=contact_return_orbit(2)
        places={name:graph.locate(address) for name,address in {
            'A':(0,0,0,0),'B':(1,-1,0,0),'C':(0,1,-1,0)}.items()}
        options=dict(source_rule='named_return',native=False,field_carriers=16,
            reference_returns=4,phases={'A':1,'B':4,'C':6})
        a=ReturnParticles(graph,places,folded=False,**options)
        b=ReturnParticles(graph,places,folded=True,**options)
        for step in range(3000):
            site=a.advance()
            self.assertEqual(site,b.advance())
            for other in graph.neighbors[site]:
                self.assertEqual(normalize(a.network.channels[site,other][-1]),
                                 normalize(b.network.channels[site,other][-1]))
            if step%101==0:
                self.assertEqual(normalize(a.bodies),normalize(b.bodies))
                self.assertEqual(a.emission_gates,b.emission_gates)
        self.assertTrue(a.source_emissions)
        self.assertTrue(all(origin=='named_return' for _,origin in a.source_origins))
        self.assertEqual(normalize(a.report()),normalize(b.report()))
        self.assertTrue(a.inventory_conserved())
        self.assertEqual(a.participation_balance()['directed_charge'],[0]*4)

    def test_fixed_bodies_keep_completed_transport_until_released(self):
        from physics.return_geometry import contact_return_orbit
        from physics.return_particles import ReturnParticles
        graph=contact_return_orbit(2)
        places={name:graph.locate(address) for name,address in {
            'A':(0,0,0,0),'B':(1,-1,0,0),'C':(0,0,1,-1)}.items()}
        world=ReturnParticles(graph,places,field=False,motion=False,native=False,
            reference_returns=8,radial_rings={name:('11','11') for name in places},
            impacts={'B':(('A',(0,1)),)})
        for _ in range(4000):world.advance()
        self.assertEqual(world.locations(),places)
        self.assertEqual(world.movements,[])
        self.assertTrue(any(body.transport_waiting for body in world.bodies.values()))
        self.assertTrue(world.inventory_conserved())
        claims={name:tuple(body.transport_waiting) for name,body in world.bodies.items()}
        world.motion_enabled=True
        for _ in range(4000):
            world.advance()
            if world.movements:break
        self.assertTrue(world.movements)
        movement=world.movements[0]
        self.assertIn(movement['continuation'],claims[movement['body']])
        self.assertTrue(world.inventory_conserved())

    def test_causal_echo_mass_and_observer_change_are_independent_measurements(self):
        from fractions import Fraction
        from physics.incidence_experiment import mass_trial
        for reference,expected in ((1,('16','1','3/2')),(2,('32','1/2','3/4'))):
            trial=mass_trial(window=32,reference_cores=reference)
            self.assertEqual(trial['signal_speed'],expected[0])
            self.assertEqual(tuple(r['measured']['inertial_mass'] for r in trial['rows']),expected[1:])
            self.assertEqual(trial['measured_reference_return'],trial['predicted_reference_return'])
            self.assertTrue(trial['result']['participants_conserved'])
            self.assertEqual(trial['result']['directed_exchange_charge'],[0]*4)
            self.assertEqual([r['full_L'] for r in trial['rows']],[24,48])
            for row in trial['rows']:
                self.assertEqual(Fraction(row['measured']['velocity'])*row['rest_word'],4*reference)

    def test_bound_assembly_disassembly_preserves_every_owner_and_debt(self):
        body=held_body(True)
        for _ in range(24):event=body.advance()
        self.assertEqual(event,'return')
        before=body.retention_reading()['energy_units']
        owners=Counter(c.participant for c in body.bound_steps)
        released=body.release_bound()
        self.assertEqual(Counter(c.participant for c in released),owners)
        self.assertEqual(before,body.retention_reading()['energy_units']+len(released))
        self.assertTrue(any(c.debts for c in released))
        for c in released:
            for d in c.debts:
                while not d.complete:d.advance()
        # No remote completion is visible until its receipt is delivered.
        self.assertFalse(all(o.closed for o in body.held_orbits.values()))
        for c in released:
            for d in c.debts:d.acknowledge()
        for _ in range(100):
            if body.advance()=='return':break
        else:self.fail('Delivered debts did not restore an executable body')

    def test_independent_event_orders_preserve_causal_marks_and_cuts(self):
        from physics.incidence_experiment import mass_trial
        baseline=None
        for order,folded,native in (('fifo',False,False),('fifo',True,True),('reverse',True,False),('random',True,False)):
            trial=mass_trial(window=8,order=order,folded=folded,native=native)
            observed=(trial['rows'],trial['echo'],trial['signal_speed'],trial['result']['clocks'])
            if baseline is None:baseline=observed
            self.assertEqual(observed,baseline)


class PrivateReturnFold(unittest.TestCase):
    def test_complete_return_fold_and_unfinished_half_rejection(self):
        from physics.incidence_body import private_returns
        for loaded in (False,True):
            a,b=held_body(loaded),held_body(loaded)
            raw=private_returns(a,31)
            folded=private_returns(b,31,folded=True)
            self.assertEqual(a.state(),b.state())
            self.assertEqual(raw['literal_contacts'],folded['literal_contacts'])
            self.assertEqual(raw['literal_contacts'],31*folded['evaluated_contacts'])
            b.advance()
            with self.assertRaises(ValueError):private_returns(b,31,folded=True)

    def test_resource_is_not_reissued_before_delivered_debt_receipt(self):
        from collections import defaultdict
        from dataclasses import replace
        from physics.return_particles import ReturnParticles,Continuation
        from physics.return_geometry import contact_return_orbit
        graph=contact_return_orbit(2)
        world=ReturnParticles(graph,{'A':0,'B':1,'C':2},field=False)
        label=world.field_free['A'].popleft()
        owner=(label,0)
        orbit=IncidenceOrbit('B',(0,1),[Participation(owner,(1,0))])
        orbit.advance()
        debt=ReturnDebt(owner,orbit.detach(owner),'B')
        while not debt.complete:debt.advance()
        count=len(world.field_free['A'])
        world._accept_participant(world.bodies['A'],OpenReturn((0,1),'return',owner,(debt,)))
        world._accept_participant(world.bodies['A'],OpenReturn((1,0),'return',(label,1)))
        self.assertEqual(len(world.field_free['A']),count)
        debt.acknowledge()
        # A local fact at B still is not a delivered message at A.
        self.assertEqual(len(world.field_free['A']),count)
        signal=Continuation('debt_settled','B','A','receipt',0,[1],payload=('B',owner))
        world._arrive(0,1,signal,defaultdict(list))
        self.assertEqual(len(world.field_free['A']),count+1)

class OutstandingTransport(unittest.TestCase):
    def test_one_continuation_waits_for_its_actual_external_return(self):
        body=held_body();body.retain((1,0),'probe',('probe',0))
        for _ in range(16):body.advance()
        self.assertEqual(len(body.pending_steps),1)
        orbit=next(iter(body.open_orbits.values()));cut=orbit.state()
        for _ in range(100):body.advance()
        self.assertEqual(len(body.pending_steps),1)
        self.assertEqual(orbit.state(),cut)
        grant=body.transport_half()
        self.assertEqual(body.orbit_closures,{})
        body.complete_transport(grant)
        self.assertEqual(body.orbit_closures[grant.owner],1)
        for _ in range(16):body.advance()
        self.assertEqual(len(body.pending_steps),1)

    def test_arrival_before_external_handover_extends_the_same_cut(self):
        body=held_body();body.retain((1,0),'probe',('probe',0))
        for _ in range(16):body.advance()
        self.assertEqual(len(body.pending_steps),1)
        orbit=next(iter(body.open_orbits.values()));crossed=tuple(e.key for e in orbit.crossed)
        body.radial.admit(OpenReturn((0,1),'arrived',('arrived',0)))
        body.synchronize()
        self.assertFalse(body.pending_steps)
        self.assertFalse(body.transport_waiting)
        self.assertEqual(tuple(e.key for e in orbit.crossed),crossed)
        self.assertEqual(len(orbit.pending),4)

    def test_cancelled_outward_return_leaves_with_its_owner(self):
        body=held_body();body.retain((1,0),'probe',('probe',0))
        for _ in range(16):body.advance()
        grant=body.pending_steps[0]
        released=body.retain((0,1),'brake',('brake',0))
        carrier=next(c for c in released if c.participant==grant.owner)
        self.assertEqual(carrier.transfer_returns,(grant,))
        self.assertFalse(body.pending_steps)
        self.assertFalse(body.transport_waiting)
