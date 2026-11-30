"""Exact existential composition with shared forms and explicit owner bindings.

Parity-only buckets stay symbolic. Mixed buckets retain their complete boundary
relation. The optional width limit returns LIMIT, never a logical answer.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from dataclasses import dataclass
import json
from pathlib import Path
import time

from cnf import evaluate, normalize, read_dimacs, variables
from cardinality import extract_defective_families, extract_families
import overlap
from relations import Factor, Forms, WidthLimit, QueryLimit


@dataclass
class Compiled:
    cnf: tuple
    keep: tuple[int, ...]
    forms: Forms
    boundary: tuple[Factor, ...]
    witnesses: tuple[tuple[int, Factor], ...]
    stats: dict

    def accepts(self, assignment):
        if not set(self.keep) <= assignment.keys():
            raise ValueError("Every retained variable needs a value")
        return all(self.forms.evaluate(factor, assignment) for factor in self.boundary)

    def extend(self, assignment):
        if not self.accepts(assignment):
            return None
        model = {v: bool(assignment.get(v, False)) for v in variables(self.cnf)}
        for variable, choice in reversed(self.witnesses):
            model[variable] = self.forms.evaluate(choice, model)
        if not evaluate(self.cnf, model):
            raise AssertionError("Reconstructed assignment violates the input")
        return model


class Compiler:
    def __init__(self, *, max_arity=18, symbolic_xor=True, symbolic_counts=True,
                 symbolic_blocks=True, max_profile_states=65536, max_defects=8,
                 max_query_states=1000000, reuse=True, diagnostics=True):
        if max_profile_states is not None and (type(max_profile_states) is not int or max_profile_states < 0):
            raise ValueError("The profile-state budget must be a nonnegative integer or None")
        if type(max_defects) is not int or max_defects < 0:
            raise ValueError("The missing-clause budget must be a nonnegative integer")
        self.forms = Forms(max_arity, symbolic_xor, symbolic_counts, symbolic_blocks,max_query_states)
        self.symbolic_blocks = symbolic_blocks and symbolic_counts
        self.max_profile_states = max_profile_states
        self.max_defects = max_defects if self.symbolic_blocks else 0
        self.reuse, self.diagnostics = reuse, diagnostics
        self.cache = {}
        self.families = []
        self.defective_families = []
        self.stats = dict(eliminations=0, symbolic_steps=0, dense_steps=0,
                          count_steps=0, count_families=0, count_coalescences=0,
                          defective_families=0, missing_clauses=0, profile_steps=0,
                          profile_evaluated_rows=0, peak_profile_states=0, peak_profile_blocks=0,
                          peak_profile_arity=0,
                          throat_steps=0,throat_readers=0,avoided_profile_states=0,
                          universal_steps=0, cache_hits=0, evaluated_rows=0, max_dense_arity=0)

    def record(self, name, amount=1):
        if self.diagnostics:
            self.stats[name] += amount

    def _inputs(self, cnf):
        factors = set()
        if self.forms.symbolic_counts:
            # Preserve full XOR groups before extracting monotone subfamilies.
            groups = defaultdict(list)
            for clause in cnf:
                groups[tuple(abs(x) for x in clause)].append(clause)
            remaining = []
            for scope, clauses in groups.items():
                parities = {sum(x < 0 for x in clause) % 2 for clause in clauses}
                if (self.forms.symbolic_xor and 1 <= len(scope) <= 3 and
                        len(clauses) == 1 << (len(scope)-1) and len(parities) == 1):
                    factors.add(self.forms.parity(scope, 1-parities.pop()))
                else:
                    remaining.extend(clauses)
            cnf, families = extract_families(normalize(remaining))
            self.families.extend(families)
            self.record("count_families", len(families))
            for family in families:
                bound = family.bound
                factors.add(self.forms.interval(family.owners, bound.lower, bound.upper))
            cnf, defective = extract_defective_families(cnf, self.max_defects)
            self.defective_families.extend(defective)
            self.record("defective_families", len(defective))
            self.record("missing_clauses", sum(len(f.missing) for f in defective))
            for family in defective:
                factors.add(self.forms.defective(family))
        groups = defaultdict(list)
        for clause in cnf:
            groups[tuple(abs(x) for x in clause)].append(clause)
        for scope, clauses in groups.items():
            if self.forms.symbolic_counts and len(clauses) == 1 and scope:
                clause = clauses[0]
                if all(x > 0 for x in clause):
                    factors.add(self.forms.interval(scope, 1, len(scope)))
                    continue
                if all(x < 0 for x in clause):
                    factors.add(self.forms.interval(scope, 0, len(scope)-1))
                    continue
            self.forms.check_width(len(scope))
            values = bytearray([1]) * (1 << len(scope))
            for clause in clauses:
                forbidden = sum(int(x < 0) << i for i, x in enumerate(clause))
                values[forbidden] = 0
            factor = self.forms.table(scope, values)
            if factor.form != self.forms.true:
                factors.add(factor)
        return self._coalesce_counts(factors)

    def _coalesce_counts(self, factors):
        if not self.forms.symbolic_counts:
            return factors
        groups, result = defaultdict(list), set()
        for factor in factors:
            if self.forms.forms[factor.form].kind in ("count", "range", "xor"):
                groups[tuple(sorted(factor.owners))].append(factor)
            else:
                result.add(factor)
        for owners, group in groups.items():
            if len(group) == 1:
                result.add(group[0])
                continue
            profiles = [self.forms.profile(f.form) for f in group]
            factor = self.forms.count(owners, bytes(all(bits) for bits in zip(*profiles)))
            if factor.form != self.forms.true:
                result.add(factor)
            self.record("count_coalescences")
        return result

    def _count_projection(self, variable, bucket):
        owners = tuple(sorted(set(bucket[0].owners)-{variable}))
        form = self.forms.forms[bucket[0].form]
        if len(bucket) == 1 and form.kind == "range":
            bound = form.payload
            result = self.forms.interval(owners, bound.lower-1, bound.upper)
            if bound.parity is None:
                choice = (self.forms.interval(owners, bound.lower-1, bound.lower-1)
                          if bound.lower else Factor(self.forms.false, ()))
            else:
                choice = self.forms.interval(owners, bound.lower-1, bound.upper-1, 1-bound.parity)
        else:
            profiles = [self.forms.profile(f.form) for f in bucket]
            profile = bytes(all(bits) for bits in zip(*profiles))
            result = self.forms.count(owners, bytes(a or b for a, b in zip(profile, profile[1:])))
            choice = self.forms.count(owners, bytes(b and not a for a, b in zip(profile, profile[1:])))
        self.record("count_steps")
        return [result], choice

    def _count_bucket(self, bucket):
        return (self.forms.symbolic_counts and
                all(self.forms.forms[f.form].kind in ("count", "range", "xor") for f in bucket) and
                all(set(f.owners) == set(bucket[0].owners) for f in bucket))

    def _elimination_key(self, variable, bucket):
        symbolic = (all(self.forms.forms[f.form].kind == "xor" for f in bucket) or
                    self._count_bucket(bucket))
        width = len({v for f in bucket for v in f.owners})
        if not self.symbolic_blocks:
            return not symbolic, width, variable
        if symbolic:
            return False, 0, width, variable
        layout = overlap.plan(self.forms, variable, bucket)
        cost = 2*layout.states if self._profile_allowed(layout) else 1 << width
        return True, cost, width, variable

    def _profile_allowed(self, layout):
        return (self.symbolic_blocks and
                layout.compresses and
                (self.max_profile_states is None or layout.states <= self.max_profile_states))

    def _overlap(self, variable, bucket, layout, *, factorized=False):
        separator = tuple(sorted(v for block in layout.blocks for v in block))
        positions = {v: i for i, v in enumerate((variable,)+separator)}
        local = tuple(sorted((f.form, tuple(positions[v] for v in f.owners)) for f in bucket))
        if self.reuse and local in self.cache:
            result, choice = self.cache[local]
            self.record("cache_hits")
            bind = lambda f: Factor(f.form, tuple(separator[i] for i in f.owners))
            return [bind(result)], bind(choice)
        operation=overlap.factorized if factorized else overlap.project
        result, choice = operation(self.forms, variable, bucket, layout)
        if self.reuse:
            indices = {v: i for i, v in enumerate(separator)}
            localize = lambda f: Factor(f.form, tuple(indices[v] for v in f.owners))
            self.cache[local] = localize(result), localize(choice)
        if factorized:
            self.record("throat_steps")
            self.record("throat_readers",2*len(bucket))
            self.record("avoided_profile_states",layout.states)
        else:
            self.record("profile_steps")
            self.record("profile_evaluated_rows", 2*layout.states)
        if self.diagnostics:
            self.stats["peak_profile_states"] = max(self.stats["peak_profile_states"], layout.states)
            self.stats["peak_profile_blocks"] = max(self.stats["peak_profile_blocks"], len(layout.blocks))
            self.stats["peak_profile_arity"] = max(self.stats["peak_profile_arity"], layout.width)
        return [result], choice

    def _symbolic(self, variable, bucket):
        pivot = min(bucket, key=lambda f: (len(f.owners), f.owners, f.form))
        left = set(pivot.owners)
        rhs = self.forms.forms[pivot.form].payload
        result = []
        for other in bucket:
            if other == pivot:
                continue
            owners = tuple(sorted(left.symmetric_difference(other.owners)))
            charge = rhs ^ self.forms.forms[other.form].payload
            result.append(self.forms.parity(owners, charge))
        choice = self.forms.parity(tuple(v for v in pivot.owners if v != variable), 1 - rhs)
        self.record("symbolic_steps")
        return result, choice

    def _universal_choice(self, variable, bucket):
        for value in (False, True):
            if all(self.forms.universal_cofactor(factor, variable, value) for factor in bucket):
                return value
        return None

    def _dense(self, variable, bucket):
        separator = tuple(sorted({v for f in bucket for v in f.owners} - {variable}))
        scope = (variable,) + separator
        positions = {v: i for i, v in enumerate(scope)}
        local = tuple(sorted((f.form, tuple(positions[v] for v in f.owners)) for f in bucket))
        if self.reuse and local in self.cache:
            result, choice = self.cache[local]
            self.record("cache_hits")
        else:
            self.forms.check_width(len(scope))
            if self.diagnostics:
                self.stats["max_dense_arity"] = max(self.stats["max_dense_arity"], len(scope))
            readers = []
            for index, binding in local:
                form = self.forms.forms[index]
                if form.kind in ("xor", "range", "count"):
                    reader = (sum(1 << p for p in binding),)
                elif form.kind in ("blocks", "defect", "throat"):
                    offset, masks = 0, []
                    for size in form.payload.sizes:
                        masks.append(sum(1 << p for p in binding[offset:offset+size]))
                        offset += size
                    reader = tuple(masks)
                else:
                    reader = binding
                readers.append((form, reader))
            low, high = bytearray(1 << len(separator)), bytearray(1 << len(separator))
            for state in range(1 << len(scope)):
                accepted = True
                for form, reader in readers:
                    if form.kind == "xor":
                        holds = (state & reader[0]).bit_count() % 2 == form.payload
                    elif form.kind in ("range", "count"):
                        count = (state & reader[0]).bit_count()
                        holds = form.payload.accepts(count) if form.kind == "range" else bool(form.payload[count])
                    elif form.kind in ("blocks", "defect", "throat"):
                        holds = self.forms.accepts_counts(form,tuple((state & mask).bit_count() for mask in reader))
                    else:
                        selected = sum(((state >> p) & 1) << i for i, p in enumerate(reader))
                        holds = bool(form.payload[selected])
                    if not holds:
                        accepted = False
                        break
                (high if state & 1 else low)[state >> 1] = accepted
            owners = tuple(range(len(separator)))
            result = self.forms.table(owners, bytes(a or b for a, b in zip(low, high)))
            choice = self.forms.table(owners, bytes(b and not a for a, b in zip(low, high)))
            if self.reuse:
                self.cache[local] = result, choice
            self.record("dense_steps")
            self.record("evaluated_rows", 1 << len(scope))
        bind = lambda f: Factor(f.form, tuple(separator[i] for i in f.owners))
        return [bind(result)], bind(choice)

    def compile(self, raw, *, keep=(), order=None):
        cnf = normalize(raw)
        self.families = []
        self.defective_families = []
        scope = set(variables(cnf))
        keep = tuple(sorted(set(keep)))
        keep_set = set(keep)
        if not keep_set <= scope:
            raise ValueError("Retained variables must occur in the normalized formula")
        if order is not None:
            order = tuple(order)
            if len(order) != len(set(order)) or set(order) != scope - keep_set:
                raise ValueError("Order must contain each eliminated input variable exactly once")
            ranks = {v: i for i, v in enumerate(order)}
        factors = self._inputs(cnf)
        witnesses = []
        while Factor(self.forms.false, ()) not in factors:
            incidents = defaultdict(list)
            for factor in factors:
                for variable in factor.owners:
                    if variable not in keep_set:
                        incidents[variable].append(factor)
            if not incidents:
                break
            if order is None:
                variable = min(incidents, key=lambda v: self._elimination_key(v, incidents[v]))
            else:
                variable = min(incidents, key=ranks.__getitem__)
            bucket = tuple(sorted(incidents[variable], key=lambda f: (f.form, f.owners)))
            if all(self.forms.forms[f.form].kind == "xor" for f in bucket):
                replacement, choice = self._symbolic(variable, bucket)
            elif self._count_bucket(bucket):
                replacement, choice = self._count_projection(variable, bucket)
            else:
                constant = self._universal_choice(variable, bucket)
                if constant is not None:
                    replacement = []
                    choice = Factor(self.forms.true if constant else self.forms.false, ())
                    self.record("universal_steps")
                else:
                    layout = overlap.plan(self.forms, variable, bucket) if self.symbolic_blocks else None
                    if layout is not None:
                        replacement, choice = self._overlap(variable, bucket, layout,
                            factorized=not self._profile_allowed(layout))
                    else:
                        replacement, choice = self._dense(variable, bucket)
            factors.difference_update(bucket)
            factors.update(f for f in replacement if f.form != self.forms.true)
            factors = self._coalesce_counts(factors)
            witnesses.append((variable, choice))
            self.record("eliminations")
        if Factor(self.forms.false, ()) in factors:
            factors = {Factor(self.forms.false, ())}
        stats = dict(self.stats)
        retained_bytes = {id(f.payload): f.payload for f in self.forms.forms if f.kind == "table"}
        retained_bytes.update({id(key[1]): key[1] for key in self.forms.tables})
        stats.update(shared_forms=len(self.forms.forms),
                     absorbed_cofactors=self.forms.absorbed_cofactors,
                     count_forms=sum(f.kind in ("count", "range") for f in self.forms.forms),
                     count_profile_bytes=sum(len(f.payload) for f in self.forms.forms if f.kind == "count"),
                     count_range_parameters=sum(2 + (f.payload.parity is not None) for f in self.forms.forms if f.kind == "range"),
                     count_family_bindings=sum(len(f.owners) for f in self.families),
                     defective_family_bindings=sum(len(f.owners) for f in self.defective_families),
                     block_forms=sum(f.kind == "blocks" for f in self.forms.forms),
                     throat_forms=sum(f.kind == "throat" for f in self.forms.forms),
                     block_profile_bytes=sum(len(f.payload.values) for f in self.forms.forms if f.kind == "blocks"),
                     defect_forms=sum(f.kind == "defect" for f in self.forms.forms),
                     defect_rule_entries=sum(len(f.payload.sizes) + sum(map(len, f.payload.missing))
                                             for f in self.forms.forms if f.kind == "defect"),
                     boundary_factors=len(factors),
                     stored_table_bytes=sum(map(len, retained_bytes.values())),
                     table_payload_bytes=sum(len(f.payload) for f in self.forms.forms if f.kind == "table"),
                     table_cache_bytes=sum(len(key[1]) for key in self.forms.tables),
                     boundary_bindings=sum(len(f.owners) for f in factors),
                     witness_bindings=sum(len(f.owners) for _, f in witnesses),
                     composition_cache_bindings=sum(len(binding) for key in self.cache for _, binding in key))
        return Compiled(cnf, keep, self.forms, tuple(factors), tuple(witnesses), stats)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("formula", type=Path)
    parser.add_argument("--max-arity", type=int, default=18)
    parser.add_argument("--no-symbolic-xor", action="store_true")
    parser.add_argument("--no-symbolic-counts", action="store_true")
    parser.add_argument("--no-symbolic-blocks", action="store_true")
    parser.add_argument("--max-profile-states", type=int, default=65536)
    parser.add_argument("--max-defects", type=int, default=8)
    parser.add_argument("--max-query-states",type=int,default=1000000)
    parser.add_argument("--no-reuse", action="store_true")
    args = parser.parse_args()
    if args.max_arity < 0:
        parser.error("max-arity must be nonnegative")
    if args.max_profile_states < 0 or args.max_defects < 0:
        parser.error("profile and missing-clause budgets must be nonnegative")
    if args.max_query_states<1:
        parser.error("query-state budget must be positive")
    cnf, declared = read_dimacs(args.formula)
    started = time.perf_counter()
    compiler = Compiler(max_arity=args.max_arity, symbolic_xor=not args.no_symbolic_xor,
                        symbolic_counts=not args.no_symbolic_counts, symbolic_blocks=not args.no_symbolic_blocks,
                        max_profile_states=args.max_profile_states, max_defects=args.max_defects,
                        max_query_states=args.max_query_states,
                        reuse=not args.no_reuse)
    try:
        compiled = compiler.compile(cnf)
        model = compiled.extend({})
        answer = dict(status="SAT" if model is not None else "UNSAT", assignment=model,
                      unspecified_variables=False, declared_variables=declared, stats=compiled.stats)
    except WidthLimit as limit:
        answer = dict(status="LIMIT", required_arity=limit.width, allowed_arity=limit.limit, stats=compiler.stats)
    except QueryLimit as limit:
        answer = dict(status="LIMIT",query_states=limit.states,allowed_query_states=limit.limit,stats=compiler.stats)
    answer["query_evaluations"]=compiler.forms.query_states
    answer["peak_query_states"]=compiler.forms.peak_query_states
    answer["seconds"] = time.perf_counter() - started
    print(json.dumps(answer, sort_keys=True))


if __name__ == "__main__":
    main()
