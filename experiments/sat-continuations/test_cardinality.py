from dataclasses import replace
from itertools import combinations
import random
import unittest

from cardinality import check_conflict, check_family, extract_families
from cnf import evaluate, normalize, variables
from composition import Compiler
from composition_benchmark import complete_nae
from test_composition import assignments, parity_boundary


def monotone_family(scope, width, positive):
    return normalize(tuple(v if positive else -v for v in group) for group in combinations(scope, width))


def bounded_parity(count):
    parity, keep = parity_boundary(count, charge=1)
    bounds = monotone_family(range(1, count+1), 3, False)
    return normalize([*parity, *bounds]), keep


class CardinalityExactness(unittest.TestCase):
    profiles = 0
    profile_valuations = 0
    family_valuations = 0
    mixed_cases = 0
    mixed_boundaries = 0

    def test_every_count_profile_up_to_eight_variables(self):
        for n in range(9):
            compiler = Compiler(max_arity=0)
            owners = tuple(10**18 + 17*i for i in range(n))
            for mask in range(1 << (n+1)):
                profile = bytes((mask >> i) & 1 for i in range(n+1))
                factor = compiler.forms.count(owners, profile)
                for state in assignments(owners):
                    self.assertEqual(compiler.forms.evaluate(factor, state), bool(profile[sum(state.values())]))
                    type(self).profile_valuations += 1
                if n and factor.owners:
                    variable = owners[0]
                    replacements, choice = compiler._count_projection(variable, [factor])
                    for boundary in assignments(owners[1:]):
                        weight = sum(boundary.values())
                        expected = bool(profile[weight] or profile[weight+1])
                        self.assertEqual(compiler.forms.evaluate(replacements[0], boundary), expected)
                        if expected:
                            selected = compiler.forms.evaluate(choice, boundary)
                            self.assertTrue(profile[weight+int(selected)])
                type(self).profiles += 1

    def test_complete_families_preserve_every_assignment(self):
        for n in range(2, 9):
            for width in range(1, min(n, 4)+1):
                for positive in (False, True):
                    cnf = monotone_family(range(1, n+1), width, positive)
                    residual, families = extract_families(cnf)
                    for family in families:
                        self.assertTrue(check_family(cnf, family))
                    for state in assignments(variables(cnf)):
                        rewritten = evaluate(residual, state) and all(
                            f.bound.accepts(sum(state[v] for v in f.owners)) for f in families)
                        self.assertEqual(evaluate(cnf, state), rewritten)
                        type(self).family_valuations += 1

    def test_missing_clause_is_not_treated_as_complete(self):
        full = complete_nae(5)
        self.assertIsNone(Compiler(max_arity=3).compile(full).extend({}))
        for removed in [clause for clause in full if all(v > 0 for v in clause)]:
            partial = normalize(c for c in full if c != removed)
            compiled = Compiler(max_arity=5).compile(partial)
            model = compiled.extend({})
            self.assertIsNotNone(model)
            self.assertTrue(evaluate(partial, model))
            _, families = extract_families(partial)
            self.assertFalse(any(f.positive for f in families))

    def test_certificates_reject_changes(self):
        cnf = monotone_family(range(1, 7), 3, False)
        _, families = extract_families(cnf)
        cert = families[0]
        self.assertTrue(check_family(cnf, cert))
        self.assertFalse(check_family(cnf, replace(cert, clauses=cert.clauses[:-1])))
        self.assertFalse(check_family(cnf, replace(cert, clauses=cert.clauses+(cert.clauses[0],))))
        self.assertFalse(check_family(cnf, replace(cert, owners=cert.owners+(cert.owners[0],))))
        self.assertFalse(check_family(cnf, replace(cert, width=2)))
        self.assertFalse(check_family(cnf, replace(cert, positive=True)))

    def test_mixed_relations_preserve_all_boundary_assignments(self):
        for seed in range(250):
            rng = random.Random(seed)
            group = tuple(sorted(rng.sample(range(1, 8), rng.randint(3, 6))))
            clauses = list(monotone_family(group, rng.choice((2, 3)), bool(seed % 2)))
            clauses.extend(tuple(v*rng.choice((-1, 1)) for v in rng.sample(range(1, 8), 3))
                           for _ in range(8+seed%12))
            cnf = normalize(clauses)
            scope = variables(cnf)
            keep = scope[:2]
            valid = {tuple(a[v] for v in keep) for a in assignments(scope) if evaluate(cnf, a)}
            for enabled in (False, True):
                compiled = Compiler(max_arity=None, symbolic_counts=enabled).compile(cnf, keep=keep)
                for boundary in assignments(keep):
                    expected = tuple(boundary[v] for v in keep) in valid
                    self.assertEqual(compiled.accepts(boundary), expected)
                    model = compiled.extend(boundary)
                    self.assertEqual(model is not None, expected)
                    if model is not None:
                        self.assertTrue(evaluate(cnf, model))
                    type(self).mixed_boundaries += 1
            type(self).mixed_cases += 1

    def test_wide_bounded_parity_has_exactly_one_true_boundary_variable(self):
        cnf, keep = bounded_parity(30)
        compiled = Compiler(max_arity=3).compile(cnf, keep=keep)
        self.assertEqual(compiled.stats["dense_steps"], 0)
        self.assertEqual(compiled.stats["boundary_factors"], 1)
        self.assertEqual(compiled.stats["boundary_bindings"], 30)
        for weight in (0, 1, 2, 3, 29, 30):
            state = {v: v <= weight for v in keep}
            self.assertEqual(compiled.accepts(state), weight == 1)
            self.assertEqual(compiled.extend(state) is not None, weight == 1)
        decision = Compiler(max_arity=3).compile(cnf)
        self.assertIsNotNone(decision.extend({}))
        self.assertEqual(decision.stats["dense_steps"], 0)

    def test_complete_nae_and_renaming(self):
        cnf = complete_nae(30)
        renamed = normalize(tuple((10**18+abs(x)*19)*(1 if x>0 else -1) for x in c) for c in cnf)
        for formula in (cnf, renamed):
            compiler = Compiler(max_arity=3)
            compiled = compiler.compile(formula)
            self.assertIsNone(compiled.extend({}))
            self.assertEqual(compiled.stats["evaluated_rows"], 0)
            self.assertEqual(compiled.stats["count_families"], 2)
            self.assertTrue(check_conflict(formula, tuple(compiler.families)))

    def test_conflicting_bounds_require_identical_owners(self):
        cnf = normalize([*monotone_family(range(1, 6), 3, True),
                         *monotone_family(range(6, 11), 3, False)])
        _, families = extract_families(cnf)
        self.assertFalse(check_conflict(cnf, families))
        full = complete_nae(5)
        _, proof = extract_families(full)
        self.assertTrue(check_conflict(full, proof))
        changed = replace(proof[0], clauses=proof[0].clauses[:-1])
        self.assertFalse(check_conflict(full, (changed, *proof[1:])))

    def test_family_certificates_belong_to_the_current_input(self):
        compiler = Compiler(max_arity=3)
        full = complete_nae(5)
        self.assertIsNone(compiler.compile(full).extend({}))
        self.assertTrue(check_conflict(full, tuple(compiler.families)))
        self.assertIsNotNone(compiler.compile([(999,)]).extend({}))
        self.assertEqual(compiler.families, [])


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(CardinalityExactness)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    print(f"profiles={CardinalityExactness.profiles} profile_valuations={CardinalityExactness.profile_valuations} "
          f"family_valuations={CardinalityExactness.family_valuations} mixed_cases={CardinalityExactness.mixed_cases} "
          f"mixed_boundaries={CardinalityExactness.mixed_boundaries}")
    raise SystemExit(0 if result.wasSuccessful() else 1)
