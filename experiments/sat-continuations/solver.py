"""An exact SAT prototype: shared forms, XOR and certified capacity relations.

The general fallback is DPLL with memoized, variable-renamed residual CNFs.
No claim of polynomial worst-case complexity or a new SAT algorithm is made.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
import json
from pathlib import Path
import time

from cnf import CNF, components, evaluate, local_form, normalize, read_dimacs, restrict, variables
from capacity import derive as derive_capacity


class Solver:
    def __init__(self, *, factor=True, xor=True, capacity=True, cache=True, diagnostics=True):
        self.factor, self.xor, self.use_cache = factor, xor, cache
        self.capacity = capacity
        self.diagnostics = diagnostics
        self.cache: dict[CNF, dict[int, bool] | None] = {}
        self.stats = dict(calls=0, forms=0, cache_hits=0, component_splits=0,
                          branches=0, xor_systems=0, xor_row_additions=0,
                          capacity_checks=0, capacity_decisions=0)

    def record(self, key, amount=1):
        if self.diagnostics:
            self.stats[key] += amount

    def solve(self, cnf: CNF) -> dict[int, bool] | None:
        cnf = normalize(cnf)
        answer = self._instance(cnf)
        if answer is not None:
            for variable in variables(cnf):
                answer.setdefault(variable, False)
            if not evaluate(cnf, answer):
                raise AssertionError("Invalid SAT witness")
        return answer

    def _instance(self, cnf: CNF) -> dict[int, bool] | None:
        self.record("calls")
        form, owners = local_form(cnf)
        if self.use_cache and form in self.cache:
            self.record("cache_hits")
            local = self.cache[form]
        else:
            self.record("forms")
            local = self._form(form)
            if self.use_cache:
                self.cache[form] = None if local is None else dict(local)
        if local is None:
            return None
        # Each occurrence gets its own binding and its own witness dictionary.
        return {owner: local.get(index, False) for index, owner in enumerate(owners, 1)}

    def _form(self, cnf: CNF) -> dict[int, bool] | None:
        assignment = {}
        while True:
            if () in cnf:
                return None
            units = {}
            for clause in cnf:
                if len(clause) == 1:
                    variable, value = abs(clause[0]), clause[0] > 0
                    if variable in units and units[variable] != value:
                        return None
                    units[variable] = value
            if not units:
                break
            assignment.update(units)
            cnf = restrict(cnf, units)
        if not cnf:
            return assignment

        parts = components(cnf) if self.factor else [cnf]
        if len(parts) > 1:
            self.record("component_splits")
            for part in parts:
                child = self._instance(part)
                if child is None:
                    return None
                assignment.update(child)
            return assignment

        if self.xor:
            rows = self._xor_rows(cnf)
            if rows is not None:
                self.record("xor_systems")
                child = self._gaussian(rows, variables(cnf))
                if child is None:
                    return None
                assignment.update(child)
                return assignment

        if self.capacity:
            self.record("capacity_checks")
            result = derive_capacity(cnf)
            if result.status != "UNKNOWN":
                self.record("capacity_decisions")
                if result.status == "UNSAT":
                    return None
                assignment.update(result.model)
                return assignment

        # Choice depends on the relation, never on diagnostic counters.
        clause = min(cnf, key=lambda c: (len(c), c))
        variable = abs(clause[0])
        self.record("branches")
        for value in (False, True):
            child = self._instance(restrict(cnf, {variable: value}))
            if child is not None:
                assignment.update(child)
                assignment[variable] = value
                return assignment
        return None

    @staticmethod
    def _xor_rows(cnf: CNF) -> list[tuple[int, int]] | None:
        """Recognize a complete parity relation, never a partial set of clauses."""
        groups = defaultdict(list)
        for clause in cnf:
            groups[tuple(abs(x) for x in clause)].append(clause)
        rows = []
        for scope, clauses in groups.items():
            if not 1 <= len(scope) <= 3 or len(clauses) != 1 << (len(scope) - 1):
                return None
            forbidden = {tuple(x < 0 for x in clause) for clause in clauses}
            parities = {sum(bits) % 2 for bits in forbidden}
            if len(parities) != 1:
                return None
            # There are exactly 2^(k-1) distinct assignments of either parity.
            rhs = 1 - parities.pop()
            rows.append((sum(1 << (v - 1) for v in scope), rhs))
        return rows

    def _gaussian(self, rows, scope) -> dict[int, bool] | None:
        basis = {}
        for mask, rhs in rows:
            while mask:
                pivot = mask.bit_length() - 1
                if pivot not in basis:
                    basis[pivot] = (mask, rhs)
                    break
                previous, bit = basis[pivot]
                mask, rhs = mask ^ previous, rhs ^ bit
                self.record("xor_row_additions")
            else:
                if rhs:
                    return None
        solution = 0
        for pivot in sorted(basis):
            mask, rhs = basis[pivot]
            if ((mask & solution).bit_count() & 1) ^ rhs:
                solution |= 1 << pivot
        return {v: bool(solution & (1 << (v - 1))) for v in scope}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("formula", type=Path)
    parser.add_argument("--no-xor", action="store_true")
    parser.add_argument("--no-capacity", action="store_true")
    parser.add_argument("--no-components", action="store_true")
    parser.add_argument("--no-cache", action="store_true")
    args = parser.parse_args()
    start = time.perf_counter()
    cnf, count = read_dimacs(args.formula)
    solver = Solver(xor=not args.no_xor, capacity=not args.no_capacity,
                    factor=not args.no_components, cache=not args.no_cache)
    answer = solver.solve(cnf)
    print(json.dumps(dict(status="SAT" if answer is not None else "UNSAT", assignment=answer,
                         unspecified_variables=False, declared_variables=count,
                         seconds=time.perf_counter() - start, stats=solver.stats), sort_keys=True))


if __name__ == "__main__":
    main()
