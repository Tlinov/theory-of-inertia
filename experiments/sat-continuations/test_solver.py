from itertools import combinations, product
from pathlib import Path
import json
import random
import subprocess
import sys
import tempfile
import unittest

from bdd import Diagram, FactoredDiagram
from cnf import components, evaluate, normalize, read_dimacs, restrict, variables, write_dimacs
from families import equality, pigeonhole, random_three, tseitin
from solver import Solver


def assignments(scope):
    return (dict(zip(scope, bits)) for bits in product((False, True), repeat=len(scope)))


def brute(cnf):
    return next((a for a in assignments(variables(cnf)) if evaluate(cnf, a)), None)


class Exactness(unittest.TestCase):
    formula_count = 0
    valuation_count = 0

    def check_formula(self, raw):
        cnf = normalize(raw)
        expected = brute(cnf)
        for options in ({}, {"xor": False}, {"factor": False, "xor": False, "cache": False}):
            answer = Solver(**options).solve(cnf)
            self.assertEqual(answer is not None, expected is not None, (cnf, options))
            if answer is not None:
                self.assertTrue(evaluate(cnf, answer))
        scope = variables(cnf)
        factored = FactoredDiagram(cnf)
        for assignment in assignments(scope):
            self.assertEqual(factored.evaluate(assignment), evaluate(cnf, assignment))
            type(self).valuation_count += 1
        for order in (scope, tuple(reversed(scope))):
            graph = Diagram(cnf, order)
            self.assertEqual(graph.root != 0, expected is not None)
            for assignment in assignments(scope):
                self.assertEqual(graph.evaluate(assignment), evaluate(cnf, assignment))
                type(self).valuation_count += 1
        type(self).formula_count += 1

    def test_all_three_variable_three_literal_formulas(self):
        clauses = [tuple((i + 1) * sign for i, sign in enumerate(signs))
                   for signs in product((-1, 1), repeat=3)]
        for mask in range(256):
            self.check_formula([c for i, c in enumerate(clauses) if mask & (1 << i)])

    def test_small_mixed_clauses(self):
        clauses = []
        for size in (1, 2, 3):
            for scope in combinations(range(1, 4), size):
                clauses.extend(tuple(v * sign for v, sign in zip(scope, signs))
                               for signs in product((-1, 1), repeat=size))
        for size in (0, 1, 2):
            for formula in combinations(clauses, size):
                self.check_formula(formula)

    def test_random_three_sat(self):
        for seed in range(120):
            n = 3 + seed % 6
            self.check_formula(random_three(n, 1 + seed % (5 * n), seed))

    def test_empty_conflict_tautology_and_aliases(self):
        for cnf in ([], [()], [(1, -1)], [(1,), (-1,)], [(1, 1, 1)],
                    [(9,), (-9, 10)], [(1, 2), (-1, -2), (1, -2), (-1, 2)]):
            self.check_formula(cnf)

    def test_residual_semantics(self):
        for seed in range(20):
            cnf = random_three(6, 15, seed)
            for prefix_bits in product((False, True), repeat=2):
                prefix = dict(zip((1, 2), prefix_bits))
                residual = restrict(cnf, prefix)
                for rest in assignments((3, 4, 5, 6)):
                    self.assertEqual(evaluate(cnf, prefix | rest), evaluate(residual, rest))

    def test_exact_exponential_frontier(self):
        for pairs in range(1, 9):
            cnf = equality(pairs, strict_three=True)
            bad = Diagram(cnf, range(1, 3 * pairs + 1))
            good_order = [v for i in range(1, pairs + 1) for v in (i, pairs + i, 2 * pairs + i)]
            good = Diagram(cnf, good_order)
            self.assertEqual(len(bad.frontier(range(1, pairs + 1))), 2 ** pairs)
            self.assertEqual(len(bad.reachable()), 3 * 2 ** pairs - 3)
            self.assertEqual(len(good.reachable()), 3 * pairs)

    def test_component_bindings_and_shared_form(self):
        cnf = equality(30, strict_three=True)
        parts = components(cnf)
        self.assertEqual(len(parts), 30)
        solver = Solver()
        answer = solver.solve(cnf)
        self.assertTrue(evaluate(cnf, answer))
        self.assertGreaterEqual(solver.stats["cache_hits"], 29)
        for i in range(1, 31):
            self.assertEqual(answer[i], answer[i + 30])
        # Reusing forms for a changed input must still change the answer.
        self.assertIsNone(solver.solve(normalize([*cnf, (1,), (-31,)])))
        factored = FactoredDiagram(cnf)
        self.assertEqual(factored.stats(), dict(shared_forms=1, participations=30,
                                               shared_nodes=3, binding_entries=90))
        self.assertTrue(factored.evaluate(answer))
        changed = dict(answer)
        changed[1] = not changed[31]
        self.assertFalse(factored.evaluate(changed))

    def test_partial_parity_is_not_promoted_to_complete_relation(self):
        clauses = [(1, 2, 3), (1, -2, -3), (-1, 2, -3), (-1, -2, 3)]
        self.assertIsNotNone(Solver._xor_rows(normalize(clauses)))
        for removed in range(4):
            partial = normalize(c for i, c in enumerate(clauses) if i != removed)
            self.assertIsNone(Solver._xor_rows(partial))
            self.check_formula(partial)

    def test_parity_and_pigeonhole_controls(self):
        for seed in range(5):
            for unsat in (False, True):
                cnf = tseitin(4, seed, unsat)
                self.check_formula(cnf)
        for n in range(2, 5):
            cnf = pigeonhole(n)
            self.assertIsNone(Solver().solve(cnf))
            self.assertIsNone(brute(cnf))

    def test_diagnostics_independence(self):
        for seed in range(30):
            cnf = random_three(8, 32, seed)
            observed = Solver()
            muted = Solver(diagnostics=False)
            changed = Solver()
            changed.stats = {key: 10 ** 50 for key in changed.stats}
            self.assertEqual(observed.solve(cnf), muted.solve(cnf))
            self.assertEqual(observed.solve(cnf), changed.solve(cnf))

    def test_dimacs(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "formula.cnf"
            cnf = equality(3, strict_three=True)
            write_dimacs(path, cnf)
            self.assertEqual(read_dimacs(path), (cnf, 9))
            path.write_text("p cnf 2 1\n3 0\n")
            with self.assertRaises(ValueError):
                read_dimacs(path)
            # A large numeric ID must not allocate or print that many unused variables.
            large = 10 ** 18
            path.write_text(f"p cnf {large} 1\n{large} 0\n")
            process = subprocess.run([sys.executable, "solver.py", str(path)],
                                     text=True, capture_output=True, check=True, timeout=3)
            answer = json.loads(process.stdout)
            self.assertEqual(answer["assignment"], {str(large): True})
            self.assertIs(answer["unspecified_variables"], False)


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(Exactness)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    print(f"formulas={Exactness.formula_count} full_valuation_comparisons={Exactness.valuation_count}")
    raise SystemExit(0 if result.wasSuccessful() else 1)
