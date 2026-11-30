from itertools import product
import json
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import unittest

from asymmetric_families import coordinate_symmetries, relation, shared_pivot
from circuit_compiler import CircuitCompiler
from circuits import Circuits, CircuitLimit
from cnf import evaluate, normalize, variables, write_dimacs
from composition import Compiler, WidthLimit
from families import random_three
import overlap
from reference import solve_reference
from test_composition import assignments


class CircuitExactness(unittest.TestCase):
    formulas = 0
    boundary_checks = 0
    cofactor_checks = 0
    batch_checks = 0
    configurations = tuple(dict(deep_context=deep, subsumption=sub, distribution_limit=limit)
                           for deep, sub, limit in ((False, False, 0), (True, False, 0),
                                                    (False, True, 0), (True, True, 0),
                                                    (False, False, 64), (True, True, 64)))

    def check_formula(self, raw):
        cnf = normalize(raw)
        scope = variables(cnf)
        keep = scope[:2]
        expected = {tuple(state[v] for v in keep) for state in assignments(scope) if evaluate(cnf, state)}
        eliminated = tuple(v for v in scope if v not in keep)
        for options in self.configurations:
            for cache in (False, True):
                for order in (None, tuple(reversed(eliminated))):
                    compiled = CircuitCompiler(cache=cache, **options).compile(cnf, keep=keep, order=order)
                    for boundary in assignments(keep):
                        accepted = tuple(boundary[v] for v in keep) in expected
                        self.assertEqual(compiled.accepts(boundary), accepted, (cnf, cache, order, options))
                        witness = compiled.extend(boundary)
                        self.assertEqual(witness is not None, accepted)
                        if witness is not None:
                            self.assertTrue(evaluate(cnf, witness))
                            self.assertTrue(all(witness[v] == boundary[v] for v in keep))
                        type(self).boundary_checks += 1
        type(self).formulas += 1

    def test_every_ternary_formula_and_small_mixed_cnfs(self):
        clauses = [tuple((i+1)*sign for i, sign in enumerate(signs)) for signs in product((-1, 1), repeat=3)]
        for mask in range(256):
            self.check_formula([c for i, c in enumerate(clauses) if (mask >> i) & 1])
        for seed in range(160):
            rng = random.Random(seed)
            cnf = [tuple(v*rng.choice((-1, 1)) for v in rng.sample(range(1, 7), rng.randint(1, 3)))
                   for _ in range(rng.randint(0, 25))]
            self.check_formula(cnf)
        for edge in ([], [()], [(1, -1)], [(1,), (-1,)], [(1, 2), (-1, -2), (-1, 2), (1, -2)]):
            self.check_formula(edge)

    def test_nested_expressions_and_all_cofactors(self):
        for seed in range(80):
            rng = random.Random(seed)
            graph = Circuits()
            scope = tuple(10**18+13*i for i in range(1, 6))
            states = list(assignments(scope))
            expressions = [(graph.variable(v), tuple(state[v] for state in states)) for v in scope]
            expressions.extend(((0, (False,)*32), (1, (True,)*32)))
            for _ in range(25):
                (a, av), (b, bv), (c, cv) = rng.choices(expressions, k=3)
                operation = rng.randrange(3)
                if operation == 0:
                    edge, values = graph.and_(a, b, c), tuple(x and y and z for x, y, z in zip(av, bv, cv))
                elif operation == 1:
                    edge, values = graph.or_(a, b, c), tuple(x or y or z for x, y, z in zip(av, bv, cv))
                else:
                    edge, values = a ^ 1, tuple(not x for x in av)
                expressions.append((edge, values))
                self.assertEqual(tuple(graph.evaluate(edge, s) for s in states), values)
            for edge, values in expressions[-5:]:
                for v in scope:
                    for bit in (False, True):
                        restricted = graph.restrict(edge, v, bit)
                        self.assertFalse(graph.support(restricted) & (1 << graph.ranks[v]))
                        for state in states:
                            expected = graph.evaluate(edge, {**state, v: bit})
                            self.assertEqual(graph.evaluate(restricted, state), expected)
                            type(self).cofactor_checks += 1

    def test_all_partial_assignments_through_nested_dags(self):
        for options in self.configurations:
            for cache in (False, True):
                graph = Circuits(cache=cache, **options)
                p, q, r, s = (graph.variable(v) for v in range(1, 5))
                expressions = (graph.or_(graph.and_(p, q), graph.and_(p ^ 1, graph.or_(r, s ^ 1))),
                               graph.and_(graph.or_(p, r), graph.or_(q, s ^ 1), graph.or_(p ^ 1, q ^ 1, r ^ 1)))
                for edge in expressions:
                    for values in product((None, False, True), repeat=4):
                        bindings = {v: b for v, b in enumerate(values, 1) if b is not None}
                        restricted = graph.restrict_assignments(edge, {**bindings, 10**20: True})
                        self.assertTrue(all(not graph.support(restricted) & graph.support(graph.variable(v))
                                            for v in bindings))
                        for state in assignments((1, 2, 3, 4)):
                            self.assertEqual(graph.evaluate(restricted, state),
                                             graph.evaluate(edge, {**state, **bindings}))
                            type(self).batch_checks += 1

    def test_deep_guards_are_retained_and_nested_contradictions_disappear(self):
        for options in self.configurations:
            for polarity in (False, True):
                graph = Circuits(**options)
                p, a, b, c = (graph.variable(v) for v in range(1, 5))
                guard = p if polarity else p ^ 1
                blocked = graph.and_(guard ^ 1, a)
                nested = graph.or_(blocked, graph.and_(b, graph.or_(blocked, c)))
                root = graph.and_(guard, nested)
                for state in assignments((1, 2, 3, 4)):
                    expected = (state[1] == polarity) and state[3] and state[4]
                    self.assertEqual(graph.evaluate(root, state), expected)
                if options["deep_context"]:
                    self.assertEqual(root, graph.and_(guard, b, c))
                # Substitution may not remove its own guard or equate distinct
                # continuations just because one boundary assignment agrees.
                self.assertNotEqual(root, graph.and_(b, c))

    def test_distribution_and_subsumption_preserve_arbitrary_boolean_operands(self):
        for options in self.configurations:
            graph = Circuits(**options)
            p, q, r, s = (graph.variable(v) for v in range(1, 5))
            a, b = graph.or_(p, q), graph.and_(r, s ^ 1)
            root = graph.and_(graph.or_(a, b), graph.or_(a, b, p ^ 1))
            projected = graph.or_(graph.and_(p, q), graph.and_(r, s))
            for state in assignments((1, 2, 3, 4)):
                self.assertEqual(graph.evaluate(root, state),
                                 (state[1] or state[2]) or (state[3] and not state[4]))
                self.assertEqual(graph.evaluate(projected, state),
                                 (state[1] and state[2]) or (state[3] and state[4]))
            if options["distribution_limit"]:
                self.assertEqual(len(graph.conjuncts(projected)), 4)

    def test_asymmetric_overlap_preserves_every_continuation(self):
        self.assertEqual(coordinate_symmetries(), ((0, 1, 2),))
        cnf = normalize([*relation(1, 2, 3), *relation(3, 4, 5)])
        keep = (1, 2, 4, 5)
        with self.assertRaises(WidthLimit):
            Compiler(max_arity=3, symbolic_blocks=False).compile(cnf, keep=keep)
        compiled = CircuitCompiler().compile(cnf, keep=keep)
        for state in assignments(keep):
            a, b, d, e = (state[v] for v in keep)
            compact = ((a or not b) and (d == e)) or (b and (d or not e))
            self.assertEqual(compiled.accepts(state), compact)
            self.assertEqual(compiled.extend(state) is not None, compact)
        self.assertTrue(compiled.accepts({1: True, 2: False, 4: False, 5: False}))
        self.assertFalse(compiled.accepts({1: False, 2: False, 4: True, 5: False}))

    def test_wide_individual_roles_have_no_count_group_to_merge(self):
        cnf, keep, triples = shared_pivot(100)
        counts = Compiler(max_arity=3)
        factors = counts._inputs(cnf)
        self.assertTrue(all(counts.forms.forms[f.form].kind == "table" for f in factors))
        layout = overlap.plan(counts.forms, 1, tuple(factors))
        self.assertEqual(layout.width, 101)
        self.assertTrue(all(len(block) == 1 for block in layout.blocks))
        self.assertFalse(layout.compresses)
        with self.assertRaises(WidthLimit):
            Compiler(max_arity=3, symbolic_blocks=False).compile(cnf, keep=keep)
        compiled = CircuitCompiler().compile(cnf, keep=keep)
        self.assertEqual(compiled.stats["maximum_bucket_variables"], 101)
        self.assertLess(compiled.stats["allocated_nodes"], 50*len(triples))
        for seed in range(80):
            rng = random.Random(seed)
            state = {v: bool(rng.randrange(2)) for v in keep}
            expected = any(evaluate(cnf, {**state, 1: bit}) for bit in (False, True))
            self.assertEqual(compiled.accepts(state), expected)
            self.assertEqual(compiled.extend(state) is not None, expected)
        for bit in (False, True):
            state = dict.fromkeys(keep, bit)
            self.assertTrue(compiled.accepts(state))
            self.assertTrue(evaluate(cnf, compiled.extend(state)))

    def test_independent_random_sat_reference(self):
        for seed in range(60):
            cnf = random_three(10, 43, seed)
            compiled = CircuitCompiler().compile(cnf)
            self.assertEqual(compiled.extend({}) is not None, solve_reference(cnf) is not None)

    def test_diagnostic_independence_and_reused_graph(self):
        for seed in range(12):
            cnf = random_three(7, 28, seed)
            observed, muted, changed = CircuitCompiler(), CircuitCompiler(diagnostics=False), CircuitCompiler()
            changed.graph.counters = {key: 10**50 for key in changed.graph.counters}
            expected = observed.compile(cnf).extend({})
            self.assertEqual(muted.compile(cnf).extend({}), expected)
            self.assertEqual(changed.compile(cnf).extend({}), expected)
            self.assertIsNone(observed.compile([(1,), (-1,)]).extend({}))
            self.assertTrue(observed.compile([(10**25,)]).extend({})[10**25])
            self.assertFalse(observed.compile([(-10**25,)]).extend({})[10**25])

    def test_limits_are_resource_outcomes_and_orders_are_checked(self):
        for budget in (dict(max_nodes=0), dict(max_edges=0), dict(max_cofactors=0)):
            with self.assertRaises(CircuitLimit):
                CircuitCompiler(**budget).compile(relation(1, 2, 3))
        for budget in (dict(max_nodes=-1), dict(max_edges=-1), dict(max_cofactors=-1), dict(distribution_limit=-1)):
            with self.assertRaises(ValueError):
                CircuitCompiler(**budget)
        for kwargs in (dict(keep=(99,)), dict(order=(1, 1, 2, 3)), dict(order=(1, 2))):
            with self.assertRaises(ValueError):
                CircuitCompiler().compile(relation(1, 2, 3), **kwargs)
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder)/"asymmetric.cnf"
            write_dimacs(path, relation(1, 2, 3))
            run = subprocess.run([sys.executable, "circuit_compiler.py", str(path), "--max-nodes", "0"],
                                 text=True, capture_output=True, check=True, timeout=3)
            self.assertEqual(json.loads(run.stdout)["status"], "LIMIT")

    def test_direct_xor_substitution_and_gates(self):
        pool = Circuits()
        v1, v2, v3, v4 = (pool.variable(i) for i in (1, 2, 3, 4))
        # Direct XOR cancellation and parity
        self.assertEqual(pool.xor_(v1, v2, v1), v2)
        self.assertEqual(pool.xor_(v1, v2 ^ 1, v1), v2 ^ 1)
        # Direct substitution of a variable by a composite XOR/Maj expression
        target = pool.maj_(v1, v2, v3)
        sub_expr = pool.xor_(v2, v4)
        substituted = pool.substitute(target, {1: sub_expr})
        for state in assignments((2, 3, 4)):
            s1 = state[2] ^ state[4]
            full_state = {**state, 1: s1}
            self.assertEqual(pool.evaluate(substituted, state), pool.evaluate(target, full_state))
            type(self).cofactor_checks += 1
        # CNF with embedded 2-XOR and 3-XOR chain substituted directly before bucket elimination
        cnf = [
            # x4 = x1 ^ x2
            (-1, -2, -4), (-1, 2, 4), (1, -2, 4), (1, 2, -4),
            # x5 = x4 ^ x3 = x1 ^ x2 ^ x3
            (-4, -3, -5), (-4, 3, 5), (4, -3, 5), (4, 3, -5),
            # Non-linear constraint on (x1, x2, x5)
            (1, 5), (2, -5), (-1, -2, 3),
        ]
        compiled = CircuitCompiler().compile(cnf, keep=(1, 2))
        self.assertGreaterEqual(compiled.stats["xor_eliminations"], 2)
        self.check_formula(cnf)


if __name__ == "__main__":
    result = unittest.TextTestRunner(verbosity=2).run(unittest.defaultTestLoader.loadTestsFromTestCase(CircuitExactness))
    print(f"formulas={CircuitExactness.formulas} boundary_checks={CircuitExactness.boundary_checks} "
          f"cofactor_checks={CircuitExactness.cofactor_checks} batch_checks={CircuitExactness.batch_checks}")
    raise SystemExit(0 if result.wasSuccessful() else 1)
