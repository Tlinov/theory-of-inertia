"""Exact existential elimination into an AND/NOT DAG, with no table fallback."""
import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import time

from circuits import Circuits, CircuitLimit
from cnf import evaluate, normalize, read_dimacs, variables


EMPTY_FROZENSET = frozenset()


def iter_bits(mask):
    while mask:
        lsb = mask & -mask
        yield lsb.bit_length() - 1
        mask ^= lsb


class XorSystem:
    """Reduced row-echelon system of affine XOR relations over GF(2)."""
    def __init__(self, graph: Circuits, *, keep=(), order=None, register_variables=True):
        self.graph = graph
        self.register_variables = register_variables
        self.rows = {}
        self.col_pivots = {}
        self.singletons = {}
        self.conflict = False
        self.keep_ranks = set()
        for v in keep:
            if register_variables:
                self.graph.variable(v)
                self.keep_ranks.add(self.graph.ranks[v])
            else:
                self.keep_ranks.add(v - 1)
        self.order_ranks = {}
        if order is not None:
            for i, v in enumerate(order):
                if register_variables:
                    self.graph.variable(v)
                    self.order_ranks[self.graph.ranks[v]] = i
                else:
                    self.order_ranks[v - 1] = i

    def _singleton(self, r):
        s = self.singletons.get(r)
        if s is None:
            s = frozenset((r,))
            self.singletons[r] = s
        return s

    def rank_of(self, owner):
        if self.register_variables:
            if owner not in self.graph.ranks:
                self.graph.variable(owner)
            return self.graph.ranks[owner]
        return owner - 1

    def owner_of(self, rank):
        if self.register_variables:
            return self.graph.owners[rank]
        return rank + 1

    def add_equation(self, literals, rhs=0):
        ranks = []
        parity = int(bool(rhs))
        for lit in literals:
            v = abs(lit)
            ranks.append(self.rank_of(v))
            if lit < 0:
                parity ^= 1
        return self.add_ranks(ranks, parity)

    def add_ranks(self, ranks, rhs=0):
        if self.conflict:
            return False
        rhs &= 1
        free = set()
        rows = self.rows
        for r in ranks:
            row = rows.get(r)
            if row is None:
                if r in free:
                    free.remove(r)
                else:
                    free.add(r)
            else:
                r_free, r_rhs = row
                rhs ^= r_rhs
                free.symmetric_difference_update(r_free)
        if not free:
            if rhs:
                self.conflict = True
            return False
        non_keep = free - self.keep_ranks if self.keep_ranks else free
        candidates = non_keep or free
        if self.order_ranks and non_keep:
            pivot_rank = min(candidates, key=lambda r: self.order_ranks.get(r, 10**18))
        elif len(candidates) == 1:
            pivot_rank = next(iter(candidates))
        else:
            col_pivots = self.col_pivots
            pivot_rank = min(candidates, key=lambda r: (len(col_pivots.get(r, ())), -r))
        free.remove(pivot_rank)
        free_frozen = frozenset(free) if free else EMPTY_FROZENSET
        pivot_single = self._singleton(pivot_rank)
        affected = self.col_pivots.pop(pivot_rank, None)
        if affected:
            for p in tuple(affected):
                old_free, old_b = rows[p]
                if not free_frozen and len(old_free) == 1:
                    new_free = EMPTY_FROZENSET
                else:
                    new_free = (old_free - pivot_single) ^ free_frozen
                rows[p] = (new_free, old_b ^ rhs)
                for c in free_frozen:
                    if c in new_free:
                        self.col_pivots.setdefault(c, set()).add(p)
                    else:
                        s = self.col_pivots.get(c)
                        if s:
                            s.discard(p)
        rows[pivot_rank] = (free_frozen, rhs)
        for c in free_frozen:
            self.col_pivots.setdefault(c, set()).add(pivot_rank)
        return True

    def canonical_rank(self, r):
        row = self.rows.get(r)
        if row is not None:
            return row
        return self._singleton(r), 0

    def canonical(self, owner):
        return self.canonical_rank(self.rank_of(owner))

    def constant_value(self, owner):
        m, b = self.canonical(owner)
        return bool(b) if not m else None

    def edge_for(self, owner, cache=None):
        r = self.rank_of(owner)
        if cache is not None and r in cache:
            return cache[r]
        free_ranks, rhs = self.canonical_rank(r)
        if not free_ranks:
            edge = rhs
        elif len(free_ranks) == 1:
            free_r = next(iter(free_ranks))
            edge = self.graph.variable(self.owner_of(free_r)) ^ rhs
        else:
            edge = self.graph.xor_(*(self.graph.variable(self.owner_of(fr))
                                     for fr in sorted(free_ranks)), rhs=bool(rhs))
        if cache is not None:
            cache[r] = edge
        return edge


def extract_xor_constraints(cnf, max_xor_arity=6):
    """Partition normalized CNF into extracted XOR parity equations and residual clauses."""
    by_vars = {}
    for idx, clause in enumerate(cnf):
        if 1 <= len(clause) <= max_xor_arity:
            key = tuple(abs(lit) for lit in clause)
            by_vars.setdefault(key, []).append((idx, clause))
    extracted_indices = set()
    xor_equations = []
    for key, items in by_vars.items():
        k = len(key)
        if k == 1:
            for idx, clause in items:
                extracted_indices.add(idx)
                xor_equations.append((key, int(clause[0] > 0)))
            continue
        needed = 1 << (k - 1)
        if len(items) < needed:
            continue
        parities = {0: [], 1: []}
        for idx, clause in items:
            neg_parity = sum(lit < 0 for lit in clause) & 1
            parities[neg_parity].append(idx)
        for neg_parity, indices in parities.items():
            if len(indices) == needed:
                extracted_indices.update(indices)
                xor_equations.append((key, 1 ^ neg_parity))
    if not xor_equations:
        return (), cnf
    residual = tuple(clause for idx, clause in enumerate(cnf) if idx not in extracted_indices)
    return tuple(xor_equations), residual


@dataclass
class CircuitCompiled:
    cnf: tuple
    keep: tuple[int, ...]
    graph: Circuits
    root: int
    witnesses: tuple[tuple[int, int], ...]
    stats: dict
    trace: tuple[dict, ...]

    def accepts(self, assignment):
        if not set(self.keep) <= assignment.keys():
            raise ValueError("Every retained variable needs a value")
        return self.graph.evaluate(self.root, assignment)

    def extend(self, assignment):
        if not self.accepts(assignment):
            return None
        model = {v: bool(assignment.get(v, False)) for v in (*variables(self.cnf), *self.graph.variables)}
        for variable, choice in reversed(self.witnesses):
            model[variable] = self.graph.evaluate(choice, model)
        if not evaluate(self.cnf, model):
            raise AssertionError("Circuit witness violates the input CNF")
        return model


class CircuitCompiler:
    def __init__(self, *, xor_substitution=True, **options):
        self.xor_substitution = xor_substitution
        self.graph = Circuits(**options)
        self.trace = []
        self.maximum_width = 0

    def _finish_trace_step(self, step, before, status):
        pool = self.graph
        step.update(status=status, allocated_nodes=len(pool.gates)-1, allocated_edges=pool.edge_entries,
                    new_nodes=len(pool.gates)-1-before["nodes"], new_edges=pool.edge_entries-before["edges"],
                    operations={k: pool.counters[k]-before["counters"][k] for k in pool.counters})

    def compile(self, raw, *, keep=(), order=None, xor_equations=()):
        cnf, pool = normalize(raw), self.graph
        xor_equations = tuple(xor_equations)
        scope = sorted(set(variables(cnf)) | {abs(v) for eq, _ in xor_equations for v in eq})
        keep = tuple(sorted(set(keep)))
        if not set(keep) <= set(scope):
            raise ValueError("Retained variables must occur in the normalized CNF")
        eliminate = set(scope)-set(keep)
        if order is not None:
            order = tuple(order)
            if len(set(order)) != len(order) or set(order) != eliminate:
                raise ValueError("Order must contain every eliminated variable exactly once")
            ranks = {v: i for i, v in enumerate(order)}
        for v in scope:
            pool.variable(v)
        extracted_xors, residual_cnf = (extract_xor_constraints(cnf)
                                        if self.xor_substitution and () not in cnf else ((), cnf))
        all_xors = (*extracted_xors, *xor_equations)
        witnesses, trace = [], []
        self.trace = trace
        maximum_width = 0
        self.maximum_width = 0
        replacements = {}
        boundary_xors = []
        if all_xors:
            xor_system = XorSystem(pool, keep=keep, order=order)
            for eq_vars, rhs in all_xors:
                xor_system.add_equation(eq_vars, rhs)
            if xor_system.conflict:
                stats = pool.snapshot(0, ())
                stats.update(eliminations=0, xor_eliminations=0, maximum_bucket_variables=0)
                return CircuitCompiled(cnf, keep, pool, 0, (), stats, ())
            edge_cache = {}
            pivot_owners = [pool.owners[r] for r in xor_system.rows if pool.owners[r] in eliminate]
            pivot_owners.sort(key=ranks.__getitem__ if order is not None
                              else lambda v: (len(xor_system.rows[pool.ranks[v]][0]), v))
            for v in pivot_owners:
                choice = xor_system.edge_for(v, edge_cache)
                replacements[v] = choice
                witnesses.append((v, choice))
                eliminate.remove(v)
                pool.record("xor_substitutions")
            for r, (free_ranks, row_rhs) in sorted(xor_system.rows.items()):
                if pool.owners[r] in keep:
                    boundary_xors.append(
                        pool.xor_(*(pool.variable(pool.owners[fr]) for fr in sorted((r, *free_ranks))),
                                  rhs=not bool(row_rhs)))
        xor_eliminations = len(witnesses)
        clauses = [pool.or_(*(replacements.get(abs(v), pool.variable(abs(v))) ^ int(v < 0) for v in clause))
                   for clause in residual_cnf]
        clauses.extend(boundary_xors)
        root = pool.and_(*clauses)
        while root > 1:
            active = [v for v in eliminate if pool.support(root) & (1 << pool.ranks[v])]
            if not active:
                break
            factors = pool.conjuncts(root)

            def bucket_key(v):
                union, count = 0, 0
                mask = 1 << pool.ranks[v]
                for factor in factors:
                    if pool.support(factor) & mask:
                        union |= pool.support(factor)
                        count += 1
                return union.bit_count(), count, v

            variable = min(active, key=ranks.__getitem__ if order is not None else bucket_key)
            mask = 1 << pool.ranks[variable]
            bucket = [f for f in factors if pool.support(f) & mask]
            rest = [f for f in factors if not pool.support(f) & mask]
            if pool.diagnostics:
                before = dict(nodes=len(pool.gates)-1, edges=pool.edge_entries, counters=dict(pool.counters))
                step = dict(variable=variable, input_factors=len(factors), bucket_factors=len(bucket),
                            factor_widths=sorted(pool.support(f).bit_count() for f in factors),
                            branched_or_factors=sum(
                                bool(f & 1) and pool.gates[f >> 1].kind == "and" and
                                any(c & 1 and pool.gates[c >> 1].kind == "and" for c in pool.gates[f >> 1].data)
                                for f in bucket))
                trace.append(step)
            try:
                joined = pool.and_(*bucket)
                width = pool.support(joined).bit_count()
                maximum_width = max(maximum_width, width)
                self.maximum_width = maximum_width
                if pool.diagnostics:
                    step["bucket_variables"] = width
                low, high = pool.restrict(joined, variable, False), pool.restrict(joined, variable, True)
                projected = pool.or_(low, high)
                choice = pool.and_(high, low ^ 1)
                root = pool.and_(*rest, projected)
            except CircuitLimit:
                if pool.diagnostics:
                    self._finish_trace_step(step, before, "LIMIT")
                raise
            assert not pool.support(root) & mask
            witnesses.append((variable, choice))
            eliminate.remove(variable)
            if pool.diagnostics:
                step.update(projected_factors=len(pool.conjuncts(projected)) if projected > 1 else 0,
                            projected_variables=pool.support(projected).bit_count(),
                            remaining_variables=pool.support(root).bit_count(),
                            output_factors=len(pool.conjuncts(root)) if root > 1 else 0)
                self._finish_trace_step(step, before, "DONE")
        if not keep:
            assert root in (0, 1)
        stats = pool.snapshot(root, witnesses)
        stats.update(eliminations=len(witnesses), xor_eliminations=xor_eliminations,
                     maximum_bucket_variables=maximum_width)
        return CircuitCompiled(cnf, keep, pool, root, tuple(witnesses), stats, tuple(trace))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("formula", type=Path)
    parser.add_argument("--max-nodes", type=int, default=100000)
    parser.add_argument("--max-edges", type=int, default=1000000)
    parser.add_argument("--max-cofactors", type=int, default=1000000)
    parser.add_argument("--no-cache", action="store_true")
    parser.add_argument("--no-deep-context", action="store_true")
    parser.add_argument("--no-subsumption", action="store_true")
    parser.add_argument("--distribution-limit", type=int, default=0)
    parser.add_argument("--trace", action="store_true")
    args = parser.parse_args()
    if min(args.max_nodes, args.max_edges, args.max_cofactors, args.distribution_limit) < 0:
        parser.error("Circuit budgets must be nonnegative")
    cnf, declared = read_dimacs(args.formula)
    started = time.perf_counter()
    compiler = CircuitCompiler(max_nodes=args.max_nodes, max_edges=args.max_edges,
                               max_cofactors=args.max_cofactors, cache=not args.no_cache,
                               deep_context=not args.no_deep_context, subsumption=not args.no_subsumption,
                               distribution_limit=args.distribution_limit)
    try:
        compiled = compiler.compile(cnf)
        model = compiled.extend({})
        result = dict(status="SAT" if model is not None else "UNSAT", assignment=model,
                      declared_variables=declared, unspecified_variables=False, stats=compiled.stats)
    except CircuitLimit as limit:
        result = dict(status="LIMIT", resource=limit.resource, required=limit.required, allowed=limit.allowed,
                      stats=compiler.graph.snapshot())
    result["seconds"] = time.perf_counter()-started
    if args.trace:
        result["trace"] = compiler.trace
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
