from dataclasses import replace
from itertools import combinations, product
import random
import unittest

from capacity import check_certificate, derive, match_requirements, project_links, restore
from cnf import evaluate, normalize, variables
from families import pigeonhole, random_three
from reference import solve_reference
from solver import Solver


def allocation(domains, strict_three=True):
    """CNF from arbitrary allowed row-to-slot incidences, not a pigeonhole tag."""
    cells = {(i, slot): v for v, (i, slot) in enumerate(
        ((i, slot) for i, domain in enumerate(domains) for slot in domain), 1)}
    clauses = [tuple(cells[i, slot] for slot in domain) for i, domain in enumerate(domains)]
    for slot in sorted({slot for domain in domains for slot in domain}):
        occupants = [v for (i, s), v in cells.items() if s == slot]
        clauses.extend((-a, -b) for a, b in combinations(occupants, 2))
    if not strict_three:
        return normalize(clauses)
    next_variable = len(cells) + 1
    result = []
    for clause in clauses:
        remaining = list(clause)
        while len(remaining) > 3:
            result.append((remaining[0], remaining[1], next_variable))
            remaining = [-next_variable] + remaining[2:]
            next_variable += 1
        result.append(tuple(remaining))
    return normalize(result)


def assignments(scope):
    for bits in product((False, True), repeat=len(scope)):
        yield dict(zip(scope, bits))


class CapacityExactness(unittest.TestCase):
    allocation_cases = 0
    arbitrary_cases = 0
    projection_valuations = 0

    def test_every_small_bipartite_relation(self):
        for rows, slots in ((3, 3), (4, 3), (3, 4)):
            for mask in range(1 << (rows * slots)):
                domains = [tuple(j for j in range(slots) if mask & (1 << (i * slots + j)))
                           for i in range(rows)]
                expected = any(len(set(choice)) == len(choice) for choice in product(*domains))
                cnf = allocation(domains)
                answer = derive(cnf)
                self.assertEqual(answer.status, "SAT" if expected else "UNSAT", domains)
                if expected:
                    self.assertTrue(evaluate(cnf, answer.model))
                else:
                    self.assertTrue(check_certificate(cnf, answer.certificate))
                type(self).allocation_cases += 1

    def test_deficient_subset_with_enough_total_slots(self):
        domains = [(0, 1), (0, 1), (0, 1), (2, 3)]
        cnf = allocation(domains)
        result = derive(cnf)
        self.assertEqual(result.status, "UNSAT")
        self.assertEqual(result.slots, 4)
        certificate = result.certificate
        self.assertEqual(len(certificate.deficient_rows), 3)
        self.assertTrue(check_certificate(cnf, certificate))

    def test_arbitrary_cnf_against_independent_solver(self):
        for seed in range(500):
            rng = random.Random(seed)
            clauses = [tuple(v * rng.choice((-1, 1)) for v in rng.sample(range(1, 8), rng.randint(1, 4)))
                       for _ in range(rng.randint(0, 30))]
            cnf = normalize(clauses)
            reference = solve_reference(cnf)
            result = derive(cnf)
            if result.status != "UNKNOWN":
                self.assertEqual(result.status == "SAT", reference is not None, cnf)
            if result.status == "UNSAT":
                self.assertTrue(check_certificate(cnf, result.certificate))
            answer = Solver().solve(cnf)
            self.assertEqual(answer is not None, reference is not None, cnf)
            if answer is not None:
                self.assertTrue(evaluate(cnf, answer))
            type(self).arbitrary_cases += 1

    def test_projection_and_reconstruction_on_every_remaining_assignment(self):
        samples = [normalize([(1, 2), (-1, 3)]), normalize([(1, 2), (-1, -2, 3)]),
                   normalize([(1, 2), (-1, 2)]), normalize([(1, 2), (-1, -2, 3), (-3, 4)])]
        samples.extend(random_three(5, 2 + seed % 10, seed) for seed in range(60))
        for cnf in samples:
            reduced, steps = project_links(cnf)
            removed = set(variables(cnf)) - set(variables(reduced))
            for residual in assignments(variables(reduced)):
                extends = any(evaluate(cnf, residual | extra) for extra in assignments(sorted(removed)))
                self.assertEqual(evaluate(reduced, residual), extends, cnf)
                if extends:
                    self.assertTrue(evaluate(cnf, restore(residual, steps, variables(cnf))))
                type(self).projection_valuations += 1

    def test_partial_relaxation_never_becomes_a_false_sat_answer(self):
        # Exactly one true variable, together with x=y: two individually
        # satisfiable relations whose conjunction has no solution.
        cnf = normalize([(1, 2), (-1, -2), (-1, 2), (1, -2)])
        self.assertEqual(derive(cnf).status, "UNKNOWN")
        self.assertIsNone(Solver().solve(cnf))

    def test_overlapping_requirements_are_not_counted_twice(self):
        cnf = normalize([(1, 2), (1, 3), (-1, -2), (-1, -3), (-2, -3)])
        result = derive(cnf)
        self.assertNotEqual(result.status, "UNSAT")
        self.assertTrue(evaluate(cnf, Solver().solve(cnf)))

    def test_mutated_certificates_are_rejected(self):
        cnf = pigeonhole(5)
        cert = derive(cnf).certificate
        self.assertTrue(check_certificate(cnf, cert))
        self.assertFalse(check_certificate(cnf, replace(cert, eliminations=())))
        self.assertFalse(check_certificate(cnf, replace(cert, deficient_rows=(0, 0))))
        self.assertFalse(check_certificate(cnf, replace(cert, deficient_rows=(999,))))
        self.assertFalse(check_certificate(cnf, replace(cert, requirements=cert.requirements[:-1])))
        self.assertFalse(check_certificate(cnf, replace(cert, groups=(tuple(v for g in cert.groups for v in g),))))
        first = cert.eliminations[0]
        changed = replace(first, positive=(first.variable,))
        self.assertFalse(check_certificate(cnf, replace(cert, eliminations=(changed,) + cert.eliminations[1:])))

    def test_matching_uses_augmenting_paths(self):
        match, deficit = match_requirements([(0, 1), (0,), (1, 2)])
        self.assertEqual(match, {0: 1, 1: 0, 2: 2})
        self.assertEqual(deficit, ())

    def test_variable_names_and_clause_order_do_not_supply_the_structure(self):
        for seed in range(10):
            rng = random.Random(seed)
            cnf = pigeonhole(8)
            scope = list(variables(cnf))
            targets = [10**18 + 17 * i for i in range(len(scope))]
            rng.shuffle(targets)
            rename = dict(zip(scope, targets))
            changed = [tuple(rename[abs(x)] * (1 if x > 0 else -1) for x in clause) for clause in cnf]
            rng.shuffle(changed)
            answer = derive(normalize(changed))
            self.assertEqual(answer.status, "UNSAT")
            self.assertTrue(check_certificate(normalize(changed), answer.certificate))


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(CapacityExactness)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    print(f"allocation_cases={CapacityExactness.allocation_cases} arbitrary_cases={CapacityExactness.arbitrary_cases} "
          f"projection_valuations={CapacityExactness.projection_valuations}")
    raise SystemExit(0 if result.wasSuccessful() else 1)
