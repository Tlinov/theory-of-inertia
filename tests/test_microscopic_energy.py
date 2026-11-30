from itertools import product,permutations
import unittest

from physics.energy_period import EnergyPeriod,ReturnUnit
from physics.return_weave import ReturnWeave,weave_contact
from physics.spatial_energy import unshared_returns,spatial_reading,spatial_work


class MicroscopicEnergy(unittest.TestCase):
    def test_every_handover_preserves_link_owners(self):
        body=EnergyPeriod.make('A',12,12)
        arrived=[ReturnUnit.make('S',i,1) for i in range(6)]
        links={link.identity for link in body.links}
        process=ReturnWeave(body.links,body.positive+arrived,list(reversed(body.negative)))
        while not process.finished:
            process.advance()
            self.assertTrue(process.inventory())
        self.assertTrue(process.closed)
        self.assertEqual((len(process.rows),len(process.opposed)),(8,4))
        self.assertEqual({link.identity for _,row in process.rows for link in row},links)
        for owner,row in process.rows:
            self.assertEqual({link.owners[0] for link in row},{u.identity for u in body.positive+arrived})
            self.assertTrue(all(link.owners[1]==owner.identity for link in row))

    def test_incomplete_weave_restores_every_old_attachment(self):
        body=EnergyPeriod.make('A',2,2);before=body.state()
        result,process=weave_contact(body.links,body.positive+[ReturnUnit.make('S',0,1)],body.negative)
        self.assertIsNone(result)
        self.assertFalse(process.closed)
        self.assertTrue(process.inventory())
        self.assertEqual(body.state(),before)

    def test_an_unfinished_mutual_return_keeps_its_owners(self):
        body=EnergyPeriod.make('A',2,2)
        body.advance()
        with self.assertRaises(ValueError):ReturnWeave(body.links,body.positive,body.negative)

    def test_complete_returns_match_integer_oracle(self):
        for a,b,r in product(range(1,7),range(1,7),range(1,5)):
            body=EnergyPeriod.make('A',a,b)
            body.admit([ReturnUnit.make('S',i,1) for i in range(r)])
            outgoing=body.scatter(1)
            if (a*b)%(a+r):
                self.assertIsNone(outgoing)
            else:
                self.assertEqual((len(body.positive),len(body.negative)),(a+r,(a*b)//(a+r)))
                self.assertEqual(len(outgoing),b-(a*b)//(a+r))
                self.assertEqual({link.owners for link in body.links},
                    {(x.identity,y.identity) for x in body.positive for y in body.negative})

    def test_bare_four_contacts_do_not_preserve_local_product(self):
        residents=[('a0',1),('a1',1),('b0',0),('b1',0)]
        incoming=('a2',1)
        original=set(residents+[incoming])
        before=sum(side for _,side in residents)
        residents[2],incoming=incoming,residents[2]
        after=sum(side for _,side in residents)
        self.assertEqual(set(residents+[incoming]),original)
        self.assertEqual((before*(4-before),after*(4-after)),(4,3))

    def test_all_port_pairs_have_finite_nonnegative_return_gaps(self):
        ports=list(permutations(range(4),2))
        for p,q in product(ports,repeat=2):
            self.assertIn(unshared_returns(p,q),range(5))
        for word in product(ports,repeat=3):
            self.assertTrue(spatial_reading(word)['identity_holds'])

    def test_counter_return_is_the_opposed_spatial_sector(self):
        for a,b in product(range(1,7),repeat=2):
            row=spatial_reading([(0,1)]*a+[(1,0)]*b)
            self.assertEqual(row['rest_energy_squared'],4*a*b)

    def test_three_direction_elastic_work_and_turning(self):
        rest=[(0,1)]*4+[(1,0)]*4+[(0,2),(2,0),(0,3),(3,0)]
        moving=[(0,1)]*10+[(1,0)]+[(0,2),(2,0),(0,3),(3,0)]
        turning=[(0,1),(1,0)]+[(0,2)]*10+[(2,0),(0,3),(3,0)]
        self.assertEqual(spatial_work(rest,moving)['counted_work'],'3')
        self.assertEqual(spatial_work(moving,turning)['counted_work'],'0')
        for word in (rest,moving,turning):
            self.assertEqual(spatial_reading(word)['rest_energy_squared'],144)
        self.assertTrue(spatial_work(rest,moving)['elastic'])
        self.assertTrue(spatial_work(moving,turning)['elastic'])


if __name__=='__main__':unittest.main()
