"""Exact continuation and witness checks for unmaterialized intersections."""
from itertools import product
import random
import unittest

from composition import Compiler
from relations import Forms, QueryLimit
from test_composition import assignments
import overlap


class ThroatExactness(unittest.TestCase):
    def test_closed_count_continuation_is_reused_across_bindings_and_witness(self):
        compiler=Compiler(max_profile_states=0)
        compiled=compiler.compile(((1,2,3),(-1,-4,-5)),keep=(2,3,4,5))
        state={2:False,3:False,4:False,5:False}
        self.assertTrue(compiled.accepts(state))
        self.assertIsNotNone(compiled.extend(state))
        opened=compiler.forms.query_states
        for _ in range(50):
            self.assertTrue(compiled.accepts(state))
            self.assertIsNotNone(compiled.extend(state))
        self.assertEqual(compiler.forms.query_states,opened)
        self.assertGreaterEqual(compiler.forms.retained_query_hits,100)

    def test_absorbed_branch_retains_false_first_witness(self):
        for sign in (1,-1):
            pool=Forms(0,True)
            factors=tuple(pool.interval(owners,1,3) if sign==1 else pool.interval(owners,0,2)
                          for owners in ((1,2,3),(3,4,5)))
            layout=overlap.plan(pool,3,factors)
            result,choice=overlap.factorized(pool,3,factors,layout)
            self.assertGreater(pool.absorbed_cofactors,0)
            for state in assignments((1,2,4,5)):
                expected=[]
                for bit in (False,True):
                    full={**state,3:bit}
                    if all(pool.evaluate(f,full) for f in factors):
                        expected.append(bit)
                self.assertEqual(pool.evaluate(result,state),bool(expected))
                self.assertEqual(pool.evaluate(choice,state),expected[0])

    def test_all_small_partial_count_relations(self):
        pool=Forms(0,True)
        for first,second in product(range(16),repeat=2):
            factors=(pool.count((1,2,3),bytes(first>>i&1 for i in range(4))),
                     pool.count((3,4,5),bytes(second>>i&1 for i in range(4))))
            layout=overlap.plan(pool,3,factors)
            result,choice=overlap.factorized(pool,3,factors,layout)
            for state in assignments((1,2,4,5)):
                low=all(pool.evaluate(f,{**state,3:False}) for f in factors)
                high=all(pool.evaluate(f,{**state,3:True}) for f in factors)
                self.assertEqual(pool.evaluate(result,state),low or high)
                self.assertEqual(pool.evaluate(choice,state),high and not low)

    def test_nested_intersections_split_previous_blocks(self):
        for seed in range(150):
            rng=random.Random(seed)
            cnf=[tuple(v*rng.choice((-1,1)) for v in rng.sample(range(1,8),3)) for _ in range(15)]
            compiled=Compiler(max_profile_states=0).compile(cnf,keep=(1,2,3))
            for state in assignments((1,2,3)):
                expected=any(all(any(candidate[abs(l)]==(l>0) for l in clause) for clause in cnf)
                             for rest in assignments((4,5,6,7)) for candidate in [{**state,**rest}])
                self.assertEqual(compiled.accepts(state),expected)
                self.assertEqual(compiled.extend(state) is not None,expected)
            self.assertEqual(compiled.stats['dense_steps'],0)

    def test_wide_intersection_has_no_profile_or_bit_table(self):
        # Two clauses have one common owner and two internally symmetric sides.
        # Each side is a single count coordinate, even for 2000 live owners.
        left=tuple(range(1,1002))
        right=(-1,)+tuple(-v for v in range(1002,2002))
        compiler=Compiler(max_arity=3,max_profile_states=10)
        compiled=compiler.compile((left,right),keep=range(2,2002))
        self.assertEqual(compiled.stats['throat_steps'],1)
        self.assertEqual(compiled.stats['dense_steps'],0)
        self.assertEqual(compiled.stats['profile_evaluated_rows'],0)
        self.assertEqual(compiled.stats['block_profile_bytes'],0)
        self.assertEqual(compiled.stats['throat_forms'],2)
        for a,b in product((False,True),repeat=2):
            state={v:a if v<1002 else b for v in range(2,2002)}
            self.assertEqual(compiled.accepts(state),a or not b)
            self.assertEqual(compiled.extend(state) is not None,a or not b)

    def test_distinct_bindings_survive_shared_lazy_form(self):
        cnf=[]
        keep=[]
        for i in range(25):
            x,a,b,c,d=(10*i+j for j in range(1,6))
            cnf.extend(((x,a,b),(-x,-c,-d)))
            keep.extend((a,b,c,d))
        compiled=Compiler(max_profile_states=0).compile(cnf,keep=keep)
        self.assertEqual(compiled.stats['throat_steps'],1)
        self.assertEqual(compiled.stats['cache_hits'],24)
        good={v:False for v in keep}
        self.assertTrue(compiled.accepts(good))
        for i in range(25):
            bad={**good,10*i+4:True,10*i+5:True}
            self.assertFalse(compiled.accepts(bad))

    def test_query_limit_never_becomes_an_unsat_answer(self):
        compiler=Compiler(max_profile_states=0,max_query_states=1)
        compiled=compiler.compile(((1,2,3),(-1,-4,-5)),keep=(2,3,4,5))
        with self.assertRaises(QueryLimit):
            compiled.accepts({2:False,3:False,4:True,5:True})
        self.assertEqual(compiler.forms.peak_query_states,2)
        self.assertEqual(compiler.forms.query_states,2)


if __name__=='__main__':
    unittest.main()
