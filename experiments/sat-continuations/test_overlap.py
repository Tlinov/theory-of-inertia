from dataclasses import replace
from itertools import combinations, product
import random
import unittest

from cardinality import DefectiveFamily, check_defective_family, extract_defective_families
from cnf import evaluate, normalize, variables
from composition import Compiler, Forms, WidthLimit
from composition_benchmark import complete_nae
import overlap
from profiles import address, coordinates
from test_cardinality import monotone_family
from test_composition import assignments, parity_boundary


class OverlapExactness(unittest.TestCase):
    profile_valuations = 0
    overlap_boundaries = 0
    defect_valuations = 0
    composed_boundaries = 0

    def test_all_small_block_profiles_and_owner_orders(self):
        pool = Forms(max_arity=0, symbolic_xor=True)
        for blocks in (((9, 2), (100,)), ((20, 5), (2, 900)), ((7, 4, 1), (3,))):
            sizes = tuple(map(len, blocks))
            size = len(tuple(coordinates(sizes)))
            owners = tuple(v for block in blocks for v in block)
            for mask in range(1 << size):
                values = bytes((mask >> i) & 1 for i in range(size))
                factor = pool.blocks(blocks, values)
                for state in assignments(owners):
                    counts = tuple(sum(state[v] for v in block) for block in blocks)
                    self.assertEqual(pool.evaluate(factor, state), bool(values[address(sizes, counts)]))
                    type(self).profile_valuations += 1
        with self.assertRaises(ValueError):
            pool.blocks(((1, 2), (2, 3)), bytes(9))
        with self.assertRaises(ValueError):
            pool.blocks(((1, 2),), bytes(4))
        with self.assertRaises(ValueError):
            pool.blocks(((1, 2),), b"\x00\x02\x00")

    def check_projection(self, pool, variable, factors, scope):
        layout = overlap.plan(pool, variable, factors)
        projected, choice = overlap.project(pool, variable, factors, layout)
        for state in assignments(tuple(v for v in scope if v != variable)):
            low = all(pool.evaluate(f, {**state, variable: False}) for f in factors)
            high = all(pool.evaluate(f, {**state, variable: True}) for f in factors)
            self.assertEqual(pool.evaluate(projected, state), low or high)
            selected = pool.evaluate(choice, state)
            self.assertEqual(selected, high and not low)
            if low or high:
                self.assertTrue(all(pool.evaluate(f, {**state, variable: selected}) for f in factors))
            type(self).overlap_boundaries += 1

    def test_all_pairs_of_partially_overlapping_ternary_count_profiles(self):
        pool = Forms(max_arity=0, symbolic_xor=True)
        for right in ((3, 4, 5), (2, 3, 4)):
            for a, b in product(range(16), repeat=2):
                left = pool.count((1, 2, 3), bytes((a >> i) & 1 for i in range(4)))
                second = pool.count(right, bytes((b >> i) & 1 for i in range(4)))
                self.check_projection(pool, 3, (left, second), sorted({1, 2, 3, *right}))

    def test_crossing_partitions_refine_and_mix_with_signed_tables(self):
        pool = Forms(max_arity=3, symbolic_xor=True)
        for seed in range(120):
            rng = random.Random(seed)
            left = pool.blocks(((1, 2, 3), (4, 5)), bytes(rng.randrange(2) for _ in range(12)))
            right = pool.blocks(((2, 4), (3, 6)), bytes(rng.randrange(2) for _ in range(9)))
            signed = pool.table((1, 3, 6), bytes(rng.randrange(2) for _ in range(8)))
            self.check_projection(pool, 3, (left, right, signed), range(1, 7))

    def test_small_tables_recover_partial_symmetries_and_cofactors(self):
        pool = Forms(max_arity=6, symbolic_xor=True)
        recovered = 0
        for n in (4, 5, 6):
            owners = tuple(10**18 + 19*(n-i) for i in range(n))
            positions = (tuple(range(0, n, 2)), tuple(range(1, n, 2)))
            sizes = tuple(map(len, positions))
            for seed in range(80):
                rng = random.Random(n*1000+seed)
                profile = bytes(rng.randrange(2) for _ in coordinates(sizes))
                values = bytes(profile[address(sizes, tuple(sum((state >> i) & 1 for i in group)
                                                           for group in positions))]
                               for state in range(1 << n))
                factor = pool.table(owners, values)
                recovered += pool.forms[factor.form].kind == "blocks"
                for index, state in enumerate(assignments(tuple(reversed(owners)))):
                    self.assertEqual(pool.evaluate(factor, state), bool(values[index]))
                for v in factor.owners:
                    for bit in (False, True):
                        expected = all(pool.evaluate(factor, {**state, v: bit})
                                       for state in assignments(tuple(x for x in factor.owners if x != v)))
                        self.assertEqual(pool.universal_cofactor(factor, v, bit), expected)
        self.assertGreater(recovered, 100)

    def test_block_forms_are_exact_when_falling_back_to_bit_tables(self):
        for seed in range(100):
            rng = random.Random(seed)
            compiler = Compiler(max_arity=6, max_profile_states=0)
            pool = compiler.forms
            first = pool.blocks(((1, 2, 3), (4, 5)), bytes(rng.randrange(2) for _ in range(12)))
            second = pool.blocks(((1, 6), (2, 4)), bytes(rng.randrange(2) for _ in range(9)))
            # The low-level dense operation also allows factors independent of v.
            result, choice = compiler._dense(1, (first, second))
            for state in assignments(range(2, 7)):
                low = all(pool.evaluate(f, {**state, 1: False}) for f in (first, second))
                high = all(pool.evaluate(f, {**state, 1: True}) for f in (first, second))
                self.assertEqual(pool.evaluate(result[0], state), low or high)
                self.assertEqual(pool.evaluate(choice, state), high and not low)

    def test_every_missing_subset_of_a_five_variable_triple_family(self):
        pool = Forms(max_arity=0, symbolic_xor=True)
        owners = tuple(range(1, 6))
        for positive in (False, True):
            full = monotone_family(owners, 3, positive)
            for mask in range(1, 1 << len(full)):
                missing = tuple(c for i, c in enumerate(full) if (mask >> i) & 1)
                present = tuple(c for c in full if c not in missing)
                family = DefectiveFamily(owners, 3, positive, present, missing)
                self.assertTrue(check_defective_family(present, family))
                factor = pool.defective(family)
                for state in assignments(owners):
                    self.assertEqual(pool.evaluate(factor, state), evaluate(present, state))
                    type(self).defect_valuations += 1
                self.check_projection(pool, 1, (factor,), owners)

    def test_four_missing_triples_allow_four_ones(self):
        cnf = monotone_family(range(1, 9), 3, False)
        missing = monotone_family(range(1, 5), 3, False)
        partial = normalize(c for c in cnf if c not in missing)
        compiler = Compiler(max_arity=3)
        compiled = compiler.compile(partial, keep=range(1, 9))
        self.assertEqual(compiled.stats["defective_families"], 1)
        for weight, expected in ((3, True), (4, True), (5, False)):
            state = {v: v <= weight for v in range(1, 9)}
            self.assertEqual(compiled.accepts(state), expected)
        cert = compiler.defective_families[0]
        self.assertTrue(check_defective_family(partial, cert))
        for changed in (replace(cert, missing=cert.missing[:-1]),
                        replace(cert, missing=cert.missing+(cert.missing[0],)),
                        replace(cert, missing=cert.missing[:-1]+(cert.clauses[0],)),
                        replace(cert, width=2), replace(cert, positive=True),
                        replace(cert, owners=cert.owners+(99,))):
            self.assertFalse(check_defective_family(partial, changed))

    def test_composed_partial_families_all_continuations_and_orders(self):
        for seed in range(120):
            rng = random.Random(seed)
            left = tuple(sorted(rng.sample(range(1, 8), 5)))
            right = tuple(sorted(rng.sample(range(1, 8), 5)))
            first = list(monotone_family(left, 3, False))
            second = list(monotone_family(right, 3, True))
            first.pop(rng.randrange(len(first)))
            if seed % 2:
                second.pop(rng.randrange(len(second)))
            mixed = [tuple(v*rng.choice((-1, 1)) for v in rng.sample(range(1, 8), 3)) for _ in range(seed % 6)]
            cnf = normalize([*first, *second, *mixed])
            scope = variables(cnf)
            keep = scope[:3]
            expected = {tuple(state[v] for v in keep) for state in assignments(scope) if evaluate(cnf, state)}
            for options in ({}, {"symbolic_blocks": False}, {"max_profile_states": 0}, {"reuse": False}):
                order = None if seed % 2 else tuple(reversed(tuple(v for v in scope if v not in keep)))
                compiled = Compiler(max_arity=7, **options).compile(cnf, keep=keep, order=order)
                for boundary in assignments(keep):
                    accepted = tuple(boundary[v] for v in keep) in expected
                    self.assertEqual(compiled.accepts(boundary), accepted, (seed, options, order))
                    self.assertEqual(compiled.extend(boundary) is not None, accepted)
                    type(self).composed_boundaries += 1

    def test_wide_partial_overlap_and_missing_clause_avoid_bit_tables(self):
        left, right = tuple(range(1, 31)), tuple(range(27, 57))
        cnf = normalize([*monotone_family(left, 3, True), *monotone_family(right, 3, False)])
        keep = tuple(v for v in range(1, 57) if v != 27)
        with self.assertRaises(WidthLimit):
            Compiler(max_arity=3, symbolic_blocks=False).compile(cnf, keep=keep)
        compiled = Compiler(max_arity=3).compile(cnf, keep=keep)
        self.assertEqual(compiled.stats["dense_steps"], 0)
        self.assertEqual(compiled.stats["peak_profile_states"], 27*4*27)
        for seed in range(100):
            rng = random.Random(seed)
            state = {v: rng.choice((False, True)) for v in keep}
            expected = any(sum(state.get(v, bit) for v in left) >= 28 and
                           sum(state.get(v, bit) for v in right) <= 2 for bit in (False, True))
            self.assertEqual(compiled.accepts(state), expected)
            self.assertEqual(compiled.extend(state) is not None, expected)
        for shared_count in range(4):
            state = {v: v < 27 or 28 <= v < 28+shared_count for v in keep}
            self.assertEqual(compiled.accepts(state), shared_count in (1, 2))
            witness = compiled.extend(state)
            if witness is not None:
                self.assertEqual(witness[27], shared_count == 1)
        partial = normalize(c for c in complete_nae(5) if c != (1, 2, 3))
        result = Compiler(max_arity=3).compile(partial)
        self.assertTrue(evaluate(partial, result.extend({})))
        self.assertEqual(result.stats["dense_steps"], 0)
        self.assertGreater(result.stats["profile_steps"], 0)

    def test_cached_profiles_keep_separate_bindings(self):
        clauses, keep = [], []
        for i in range(30):
            a, b, c, d, e = (5*i+j for j in range(1, 6))
            clauses.extend([(a, b, c), (-a, d, e)])
            keep.extend((b, c, d, e))
        compiled = Compiler(max_arity=3).compile(clauses, keep=keep)
        self.assertEqual(compiled.stats["profile_steps"], 1)
        self.assertEqual(compiled.stats["cache_hits"], 29)
        good = {v: v % 5 == 2 for v in keep}
        self.assertTrue(compiled.accepts(good))
        self.assertIsNotNone(compiled.extend(good))
        for i in range(30):
            changed = dict(good)
            changed[5*i+2] = False
            self.assertFalse(compiled.accepts(changed))

    def test_budgets_and_input_certificates(self):
        partial = normalize(c for c in complete_nae(5) if c != (1, 2, 3))
        self.assertFalse(extract_defective_families(partial, 0)[1])
        self.assertEqual(len(extract_defective_families(partial, 1)[1]), 1)
        # The potential complement has choose(100,50) members: do not enumerate.
        sparse = normalize([tuple(range(1, 51)), tuple(range(26, 76)), tuple(range(51, 101))])
        self.assertEqual(extract_defective_families(sparse, 8), (sparse, ()))
        compiler = Compiler(max_arity=3)
        compiler.compile(partial)
        self.assertEqual(len(compiler.defective_families), 1)
        compiler.compile([(999,)])
        self.assertEqual(compiler.defective_families, [])
        for config in ({"max_profile_states": -1}, {"max_defects": -1}):
            with self.assertRaises(ValueError):
                Compiler(**config)

    def test_count_regions_can_carry_parity_without_the_xor_backend(self):
        cnf, keep = parity_boundary(30)
        compiled = Compiler(max_arity=3, symbolic_xor=False).compile(cnf, keep=keep)
        self.assertEqual(compiled.stats["dense_steps"], 0)
        for weight in range(31):
            state = {v: v <= weight for v in keep}
            self.assertEqual(compiled.accepts(state), bool(weight % 2))
            self.assertEqual(compiled.extend(state) is not None, bool(weight % 2))


if __name__ == "__main__":
    result = unittest.TextTestRunner(verbosity=2).run(unittest.defaultTestLoader.loadTestsFromTestCase(OverlapExactness))
    print(f"profile_valuations={OverlapExactness.profile_valuations} overlap_boundaries={OverlapExactness.overlap_boundaries} "
          f"defect_valuations={OverlapExactness.defect_valuations} composed_boundaries={OverlapExactness.composed_boundaries}")
    raise SystemExit(0 if result.wasSuccessful() else 1)
