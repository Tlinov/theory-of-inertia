"""Exact Boolean expression DAGs with complemented edges; no assignment tables."""
from dataclasses import dataclass


class CircuitLimit(Exception):
    def __init__(self, resource, required, allowed):
        super().__init__(f"Circuit {resource} {required} exceeds limit {allowed}")
        self.resource, self.required, self.allowed = resource, required, allowed


@dataclass(frozen=True)
class Gate:
    kind: str
    data: int | tuple[int, ...]
    support: int


class Circuits:
    """Edge 0 is false, edge 1 true; edge^1 complements any expression.

    Supports are bit masks over compact variable ranks, never variable IDs.
    Interning shares identical syntax, without an oracle for function equality.
    """
    def __init__(self, *, max_nodes=100000, max_edges=1000000, max_cofactors=1000000,
                 cache=True, diagnostics=True, deep_context=True, subsumption=True,
                 distribution_limit=0):
        for limit in (max_nodes, max_edges, max_cofactors):
            if limit is not None and (type(limit) is not int or limit < 0):
                raise ValueError("Circuit budgets must be nonnegative integers or None")
        self.max_nodes, self.max_edges, self.max_cofactors = max_nodes, max_edges, max_cofactors
        if type(distribution_limit) is not int or distribution_limit < 0:
            raise ValueError("Distribution limit must be a nonnegative integer")
        self.cache_enabled, self.diagnostics = cache, diagnostics
        self.deep_context, self.subsumption = deep_context, subsumption
        self.distribution_limit = distribution_limit
        self.gates = [Gate("constant", 0, 0)]
        self.unique, self.variables, self.ranks = {}, {}, {}
        self.owners = []
        self.cofactors = {}
        self.xor_children = {}
        self.edge_entries = 0
        self.counters = dict(intern_requests=0, intern_hits=0, cofactor_visits=0,
                             cofactor_hits=0, factorizations=0, and_calls=0,
                             context_restrictions=0, context_changes=0, context_conflicts=0,
                             context_discharged=0, subsumption_tests=0, subsumed_factors=0,
                             distributions=0, distribution_pairs=0, distribution_skipped=0,
                             xor_substitutions=0, substitution_visits=0)

    def record(self, name, amount=1):
        if self.diagnostics:
            self.counters[name] += amount

    @staticmethod
    def check_limit(resource, required, allowed):
        if allowed is not None and required > allowed:
            raise CircuitLimit(resource, required, allowed)

    def _intern(self, kind, data, support):
        self.record("intern_requests")
        key = kind, data
        if key in self.unique:
            self.record("intern_hits")
            return self.unique[key]
        added = len(data) if kind == "and" else 0
        self.check_limit("nodes", len(self.gates), self.max_nodes)
        self.check_limit("edges", self.edge_entries+added, self.max_edges)
        edge = 2*len(self.gates)
        self.gates.append(Gate(kind, data, support))
        self.unique[key] = edge
        self.edge_entries += added
        return edge

    def variable(self, owner):
        if type(owner) is not int or owner <= 0:
            raise ValueError("Variable identifiers must be positive integers")
        if owner not in self.variables:
            if owner not in self.ranks:
                self.ranks[owner] = len(self.owners)
                self.owners.append(owner)
            self.variables[owner] = self._intern("variable", owner, 1 << self.ranks[owner])
        return self.variables[owner]

    def support(self, edge):
        return self.gates[edge >> 1].support

    def conjuncts(self, edge):
        node = self.gates[edge >> 1]
        return node.data if not edge & 1 and node.kind == "and" else (edge,)

    def and_(self, *edges):
        self.record("and_calls")
        pending = list(edges)
        while True:
            terms = set()
            while pending:
                edge = pending.pop()
                if edge == 0:
                    return 0
                if edge == 1 or edge in terms:
                    continue
                if edge ^ 1 in terms:
                    return 0
                node = self.gates[edge >> 1]
                if not edge & 1 and node.kind == "and":
                    pending.extend(node.data)
                else:
                    terms.add(edge)
            # Within a conjunction its other operands are true. Apply only
            # Boolean identities, including p & (p|q), p & (!p|q).
            changed, reduced = False, []
            for edge in sorted(terms):
                node = self.gates[edge >> 1]
                if edge & 1 and node.kind == "and":
                    if any(child ^ 1 in terms for child in node.data):
                        changed = True
                        continue
                    remaining = tuple(child for child in node.data if child not in terms)
                    if len(remaining) != len(node.data):
                        reduced.append(self.and_(*remaining) ^ 1)
                        changed = True
                        continue
                reduced.append(edge)
            if changed:
                pending = reduced
                continue
            # Retain literal guards while substituting them through the entire
            # other operand. Never assume the operand being simplified is true.
            # Restart when substitution exposes further literal guards.
            if self.deep_context:
                literals = [e for e in sorted(terms) if self.gates[e >> 1].kind == "variable"]
                others = sorted(terms-set(literals))
                reduced = others[:]
                mask, values = 0, 0
                for literal in literals:
                    mask |= self.support(literal)
                    if not literal & 1:
                        values |= self.support(literal)
                for i, edge in enumerate(reduced):
                    if not self.support(edge) & mask:
                        continue
                    self.record("context_restrictions")
                    replacement = self._restrict_mask(edge, mask, values)
                    if replacement != edge:
                        self.record("context_changes")
                    if replacement == 0:
                        self.record("context_conflicts")
                        return 0
                    if replacement == 1:
                        self.record("context_discharged")
                    reduced[i] = replacement
                if reduced != others:
                    pending = [*literals, *reduced]
                    continue
            if self.subsumption:
                # All nonliteral terms remaining after flattening are ORs.
                # A smaller disjunction implies a larger one containing it.
                clauses = [e for e in terms if self.gates[e >> 1].kind == "and"]
                by_anchor, level, previous_length, removed = {}, [], 0, set()
                for edge in sorted(clauses, key=lambda e: (len(self.gates[e >> 1].data), e)):
                    children = frozenset(self.gates[edge >> 1].data)
                    if len(children) != previous_length:
                        for previous in level:
                            by_anchor.setdefault(min(previous), []).append(previous)
                        level, previous_length = [], len(children)
                    # Equal-size sets cannot strictly contain each other;
                    # identical ones already share an interned edge. A smaller
                    # subset must have its anchor among this clause's children.
                    candidates = (previous for child in sorted(children) for previous in by_anchor.get(child, ()))
                    for previous in candidates:
                        self.record("subsumption_tests")
                        if previous <= children:
                            removed.add(edge)
                            break
                    else:
                        level.append(children)
                if removed:
                    self.record("subsumed_factors", len(removed))
                    pending = sorted(terms-removed)
                    continue
            break
        if not terms:
            return 1
        if len(terms) == 1:
            return terms.pop()
        children = tuple(sorted(terms))
        support = 0
        for child in children:
            support |= self.support(child)
        return self._intern("and", children, support)

    def or_(self, *edges):
        terms = set(edges) - {0}
        if 1 in terms or any(edge ^ 1 in terms for edge in terms):
            return 1
        if not terms:
            return 0
        if len(terms) == 1:
            return terms.pop()
        groups = [set(self.conjuncts(edge)) for edge in sorted(terms)]
        common = set.intersection(*groups)
        if common:
            self.record("factorizations")
            residuals = [self.and_(*sorted(group-common)) for group in groups]
            return self.and_(*sorted(common), self.or_(*residuals))
        if self.distribution_limit and len(groups) == 2:
            pairs = len(groups[0])*len(groups[1])
            if 1 < pairs <= self.distribution_limit:
                self.record("distributions")
                self.record("distribution_pairs", pairs)
                return self.and_(*(self.or_(a, b) for a in sorted(groups[0]) for b in sorted(groups[1])))
            if pairs > self.distribution_limit:
                self.record("distribution_skipped")
        return self.and_(*(edge ^ 1 for edge in sorted(terms))) ^ 1

    def _xor_pair(self, a, b):
        if a == 0:
            return b
        if b == 0:
            return a
        if a == 1:
            return b ^ 1
        if b == 1:
            return a ^ 1
        if a == b:
            return 0
        if a == (b ^ 1):
            return 1
        parity = (a & 1) ^ (b & 1)
        u, v = a & ~1, b & ~1
        if u > v:
            u, v = v, u
        left = self.and_(u, v ^ 1)
        right = self.and_(u ^ 1, v)
        raw_and = self.and_(left ^ 1, right ^ 1)
        if raw_and > 1 and not (raw_and & 1):
            children = self.gates[raw_and >> 1].data
            if children == tuple(sorted((left ^ 1, right ^ 1))):
                self.xor_children[raw_and >> 1] = (u, v)
        return (raw_and ^ 1) ^ parity

    def xor_(self, *edges, rhs=False):
        parity = int(bool(rhs))
        pending = list(reversed(edges))
        terms = set()
        while pending:
            edge = pending.pop()
            if edge < 2:
                parity ^= edge
                continue
            children = self.xor_children.get(edge >> 1)
            if children is not None:
                parity ^= (edge & 1) ^ 1
                pending.extend(reversed(children))
                continue
            parity ^= edge & 1
            pos = edge & ~1
            if pos in terms:
                terms.remove(pos)
            else:
                terms.add(pos)
        if not terms:
            return parity
        ordered = sorted(terms)
        while len(ordered) > 1:
            nxt = []
            for i in range(0, len(ordered), 2):
                if i + 1 < len(ordered):
                    nxt.append(self._xor_pair(ordered[i], ordered[i + 1]))
                else:
                    nxt.append(ordered[i])
            ordered = nxt
        return ordered[0] ^ parity

    def maj_(self, a, b, c):
        if a == b or a == c:
            return a
        if b == c:
            return b
        if a == (b ^ 1):
            return c
        if a == (c ^ 1):
            return b
        if b == (c ^ 1):
            return a
        return self.or_(self.and_(a, b), self.and_(a, c), self.and_(b, c))

    def ite_(self, cond, then_edge, else_edge):
        if cond == 0:
            return else_edge
        if cond == 1:
            return then_edge
        if then_edge == else_edge:
            return then_edge
        if then_edge == (else_edge ^ 1):
            return self.xor_(cond, else_edge)
        if then_edge == cond:
            return self.or_(cond, else_edge)
        if then_edge == (cond ^ 1):
            return self.and_(cond ^ 1, else_edge)
        if else_edge == cond:
            return self.and_(cond, then_edge)
        if else_edge == (cond ^ 1):
            return self.or_(cond ^ 1, then_edge)
        return self.or_(self.and_(cond, then_edge), self.and_(cond ^ 1, else_edge))

    def substitute(self, edge, replacements):
        if edge < 2 or not replacements:
            return edge
        edge_support = self.support(edge)
        active = {}
        mask = 0
        all_constant = True
        values = 0
        for owner, target in replacements.items():
            rank = self.ranks.get(owner)
            if rank is None:
                continue
            bit = 1 << rank
            if not (edge_support & bit):
                continue
            if target == self.variables.get(owner):
                continue
            active[owner] = target
            mask |= bit
            if target < 2:
                if target == 1:
                    values |= bit
            else:
                all_constant = False
        if not mask:
            return edge
        if all_constant:
            return self._restrict_mask(edge, mask, values)
        self.record("xor_substitutions")
        memo = {}

        def known(child):
            if not (self.support(child) & mask):
                return child
            res = memo.get(child >> 1)
            return None if res is None else res ^ (child & 1)

        pending = [edge >> 1]
        while pending:
            index = pending.pop()
            if index in memo:
                continue
            node = self.gates[index]
            if node.kind == "variable":
                result = active.get(node.data, self.variables[node.data])
            else:
                missing = {child >> 1 for child in node.data if known(child) is None}
                if missing:
                    pending.append(index)
                    pending.extend(sorted(missing, reverse=True))
                    continue
                result = self.and_(*(known(child) for child in node.data))
            memo[index] = result
            self.record("substitution_visits")
        return memo[edge >> 1] ^ (edge & 1)

    def restrict(self, edge, owner, value):
        rank = self.ranks.get(owner)
        if rank is None:
            return edge
        mask = 1 << rank
        return self._restrict_mask(edge, mask, mask if value else 0)

    def restrict_assignments(self, edge, assignment):
        mask, values = 0, 0
        for owner, value in assignment.items():
            rank = self.ranks.get(owner)
            if rank is not None:
                mask |= 1 << rank
                if value:
                    values |= 1 << rank
        return self._restrict_mask(edge, mask, values)

    def _restrict_mask(self, edge, mask, values):
        mask &= self.support(edge)
        if not mask:
            return edge
        values &= mask
        memo = self.cofactors if self.cache_enabled else {}

        def key_for(index):
            local = mask & self.gates[index].support
            return index, local, values & local

        def known(child):
            if not self.support(child) & mask:
                return child
            result = memo.get(key_for(child >> 1))
            return None if result is None else result ^ (child & 1)

        result = known(edge)
        if result is not None:
            self.record("cofactor_hits")
            return result
        pending = [edge >> 1]
        while pending:
            index = pending.pop()
            key = key_for(index)
            if key in memo:
                self.record("cofactor_hits")
                continue
            node = self.gates[index]
            if node.kind == "variable":
                result = int(bool(values & node.support))
            else:
                missing = {child >> 1 for child in node.data if known(child) is None}
                if missing:
                    pending.append(index)
                    pending.extend(sorted(missing, reverse=True))
                    continue
                result = self.and_(*(known(child) for child in node.data))
            self.check_limit("cofactors", len(memo)+1, self.max_cofactors)
            memo[key] = result
            self.record("cofactor_visits")
        return memo[key_for(edge >> 1)] ^ (edge & 1)

    def reachable(self, roots):
        reached, pending = set(), [edge >> 1 for edge in roots]
        while pending:
            index = pending.pop()
            if index == 0 or index in reached:
                continue
            reached.add(index)
            node = self.gates[index]
            if node.kind == "and":
                pending.extend(edge >> 1 for edge in node.data)
        return reached

    def evaluate(self, edge, assignment):
        values = {0: False}
        read = lambda child: values[child >> 1] != bool(child & 1)
        for index in sorted(self.reachable((edge,))):
            node = self.gates[index]
            values[index] = (bool(assignment[node.data]) if node.kind == "variable"
                             else all(read(child) for child in node.data))
        return read(edge)

    def snapshot(self, root=None, witnesses=()):
        stats = dict(self.counters, allocated_nodes=len(self.gates)-1, allocated_edges=self.edge_entries,
                     cofactor_cache_entries=len(self.cofactors),
                     support_bits=sum(g.support.bit_length() for g in self.gates),
                     variable_bindings=len(self.variables))
        if root is None:
            return stats
        boundary = self.reachable((root,))
        retained = self.reachable((root, *(edge for _, edge in witnesses)))
        stats.update(boundary_nodes=len(boundary),
                    boundary_edges=sum(len(self.gates[i].data) for i in boundary if self.gates[i].kind == "and"),
                    retained_nodes=len(retained),
                    retained_edges=sum(len(self.gates[i].data) for i in retained if self.gates[i].kind == "and"),
                    witness_roots=len(witnesses))
        return stats
