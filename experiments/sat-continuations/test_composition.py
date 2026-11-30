from itertools import product
import json
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import unittest

from composition import Compiler, Forms, WidthLimit
from cnf import evaluate, normalize, variables, write_dimacs
from families import random_three, tseitin
from reference import solve_reference


def assignments(scope):
    for bits in product((False, True), repeat=len(scope)):
        yield dict(zip(scope, bits))


def repeated_relation(blocks):
    clauses = []
    for i in range(1, blocks + 1):
        a, x, y = i, blocks + i, 2 * blocks + i
        clauses.extend([(a, x, y), (-a, x), (-a, y)])
    return normalize(clauses), tuple(range(blocks + 1, 3 * blocks + 1))


def parity_boundary(count, charge=1):
    clauses = []
    for i in range(1, count + 1):
        scope = (i, count + i) if i == 1 else (i, count + i - 1, count + i)
        for bits in product((False, True), repeat=len(scope)):
            if sum(bits) % 2:
                clauses.append(tuple(-v if bit else v for v, bit in zip(scope, bits)))
    clauses.append((2 * count if charge else -2 * count,))
    return normalize(clauses), tuple(range(1, count + 1))


class CompositionExactness(unittest.TestCase):
    formulas = 0
    boundary_checks = 0

    def check_formula(self, raw):
        cnf = normalize(raw)
        scope = variables(cnf)
        keep = scope[:2]
        expected = {tuple(a[v] for v in keep) for a in assignments(scope) if evaluate(cnf, a)}
        eliminate = tuple(v for v in scope if v not in keep)
        for options in ({}, {"symbolic_xor": False}, {"reuse": False}):
            for order in (None, tuple(reversed(eliminate))):
                compiled = Compiler(max_arity=None, **options).compile(cnf, keep=keep, order=order)
                for boundary in assignments(keep):
                    accepted = tuple(boundary[v] for v in keep) in expected
                    self.assertEqual(compiled.accepts(boundary), accepted, (cnf, options, order))
                    witness = compiled.extend(boundary)
                    self.assertEqual(witness is not None, accepted)
                    if witness is not None:
                        self.assertTrue(evaluate(cnf, witness))
                        self.assertTrue(all(witness[v] == boundary[v] for v in keep))
                    type(self).boundary_checks += 1
        type(self).formulas += 1

    def test_every_three_literal_formula_on_three_variables(self):
        clauses = [tuple((i+1)*sign for i, sign in enumerate(signs)) for signs in product((-1, 1), repeat=3)]
        for mask in range(256):
            self.check_formula([clause for i, clause in enumerate(clauses) if mask & (1 << i)])

    def test_random_mixed_relations(self):
        for seed in range(160):
            rng = random.Random(seed)
            clauses = [tuple(v*rng.choice((-1, 1)) for v in rng.sample(range(1, 7), rng.randint(1, 3)))
                       for _ in range(rng.randint(0, 25))]
            self.check_formula(clauses)
        for edge in ([], [()], [(1, -1)], [(1,), (-1,)], [(1, 2), (-1, -2), (-1, 2), (1, -2)]):
            self.check_formula(edge)

    def test_every_ternary_truth_table_and_binding(self):
        pool = Forms(max_arity=3, symbolic_xor=True)
        owners = (10**18, 17, 999)
        for mask in range(256):
            table = bytes((mask >> i) & 1 for i in range(8))
            factor = pool.table(owners, table)
            for i in range(8):
                state = {v: bool((i >> j) & 1) for j, v in enumerate(owners)}
                self.assertEqual(pool.evaluate(factor, state), bool(table[i]))

    def test_shared_composition_keeps_separate_owners(self):
        cnf, keep = repeated_relation(100)
        compiled = Compiler().compile(cnf, keep=keep)
        self.assertGreaterEqual(compiled.stats["cache_hits"], 99)
        self.assertEqual(compiled.stats["dense_steps"], 0)
        self.assertEqual(compiled.stats["throat_steps"], 1)
        self.assertEqual(compiled.stats["boundary_bindings"], 200)
        good = {v: v <= 200 for v in keep}
        self.assertTrue(compiled.accepts(good))
        self.assertTrue(evaluate(cnf, compiled.extend(good)))
        changed = dict(good)
        changed[150] = False
        self.assertFalse(compiled.accepts(changed))

    def test_long_parity_stays_symbolic_at_a_wide_boundary(self):
        cnf, keep = parity_boundary(30)
        compiled = Compiler(max_arity=3).compile(cnf, keep=keep)
        self.assertEqual(compiled.stats["dense_steps"], 0)
        self.assertEqual(compiled.stats["boundary_bindings"], 30)
        for seed in range(20):
            rng = random.Random(seed)
            assignment = {v: bool(rng.randrange(2)) for v in keep}
            expected = sum(assignment.values()) % 2 == 1
            self.assertEqual(compiled.accepts(assignment), expected)
            self.assertEqual(compiled.extend(assignment) is not None, expected)
        with self.assertRaises(WidthLimit):
            Compiler(max_arity=3, symbolic_xor=False, symbolic_blocks=False).compile(cnf, keep=keep)

    def test_independent_reference(self):
        for seed in range(30):
            cnf = random_three(10, 43, seed)
            answer = Compiler(max_arity=10).compile(cnf).extend({})
            self.assertEqual(answer is not None, solve_reference(cnf) is not None)
        for seed in range(5):
            for unsat in (False, True):
                cnf = tseitin(12, seed, unsat)
                compiled = Compiler(max_arity=3).compile(cnf)
                self.assertEqual(compiled.extend({}) is None, unsat)
                self.assertEqual(compiled.stats["dense_steps"], 0)

    def test_diagnostic_independence_and_reused_compiler(self):
        for seed in range(20):
            cnf = random_three(7, 28, seed)
            observed, muted, changed = Compiler(), Compiler(diagnostics=False), Compiler()
            changed.stats = {key: 10**50 for key in changed.stats}
            expected = observed.compile(cnf).extend({})
            self.assertEqual(muted.compile(cnf).extend({}), expected)
            self.assertEqual(changed.compile(cnf).extend({}), expected)
            self.assertIsNone(observed.compile([(1,), (-1,)]).extend({}))

    def test_limits_and_invalid_orders(self):
        cnf = normalize([(1, 2, 3), (-1, 4, 5)])
        with self.assertRaises(WidthLimit):
            Compiler(max_arity=3, symbolic_blocks=False).compile(cnf, keep=(2, 3, 4, 5))
        with self.assertRaises(ValueError):
            Compiler().compile(cnf, order=(1, 1, 2, 3, 4, 5))
        with self.assertRaises(ValueError):
            Compiler().compile(cnf, keep=(999,))
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder)/"wide.cnf"
            write_dimacs(path, cnf)
            process = subprocess.run([sys.executable, "composition.py", str(path), "--max-arity", "2"],
                                     capture_output=True, text=True, check=True, timeout=3)
            self.assertEqual(json.loads(process.stdout)["status"], "LIMIT")


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(CompositionExactness)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    print(f"formulas={CompositionExactness.formulas} boundary_checks={CompositionExactness.boundary_checks}")
    raise SystemExit(0 if result.wasSuccessful() else 1)
