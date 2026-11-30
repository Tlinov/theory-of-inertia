"""Derive a matching relaxation from CNF and certify any Hall obstruction.

Every decision is checked: UNSAT by replaying eliminations and a Hall witness,
SAT against the input CNF. A successful relaxation may still return UNKNOWN.
"""
from __future__ import annotations

from collections import defaultdict, deque
from dataclasses import dataclass
from itertools import combinations

from cnf import CNF, Clause, evaluate, normalize, variables


@dataclass(frozen=True)
class Elimination:
    variable: int
    positive: Clause
    negative: Clause


@dataclass(frozen=True)
class HallCertificate:
    eliminations: tuple[Elimination, ...]
    requirements: tuple[Clause, ...]
    groups: tuple[tuple[int, ...], ...]
    deficient_rows: tuple[int, ...]


@dataclass
class Result:
    status: str
    model: dict[int, bool] | None
    certificate: HallCertificate | None
    eliminated: int
    requirements: int
    slots: int


def project_links(cnf: CNF) -> tuple[CNF, tuple[Elimination, ...]]:
    """Existentially remove links with exactly one positive and negative use.

    (v OR A) AND (NOT v OR B) becomes (A OR B). This removes clauses;
    it never enumerates assignments or creates the full resolution closure.
    Purely negative exclusion clauses are preserved for capacity extraction.
    """
    cnf = normalize(cnf)
    active = {i: frozenset(c) for i, c in enumerate(cnf)}
    inverse = {c: i for i, c in active.items()}
    uses = defaultdict(set)
    for i, clause in active.items():
        for literal in clause:
            uses[literal].add(i)
    pending = deque(variables(cnf))
    queued = set(pending)
    steps = []
    next_id = len(active)
    while pending:
        v = pending.popleft()
        queued.remove(v)
        if len(uses[v]) != 1 or len(uses[-v]) != 1:
            continue
        p, n = next(iter(uses[v])), next(iter(uses[-v]))
        positive, negative = active[p], active[n]
        if all(x < 0 for x in negative):
            continue
        resolvent = (positive - {v}) | (negative - {-v})
        steps.append(Elimination(v, tuple(sorted(positive)), tuple(sorted(negative))))
        affected = {abs(x) for x in positive | negative}
        for i in (p, n):
            clause = active.pop(i)
            del inverse[clause]
            for literal in clause:
                uses[literal].remove(i)
        if not any(-x in resolvent for x in resolvent) and resolvent not in inverse:
            active[next_id] = resolvent
            inverse[resolvent] = next_id
            for literal in resolvent:
                uses[literal].add(next_id)
            next_id += 1
        if not resolvent:
            break
        for other in sorted(affected - {v}):
            if other not in queued:
                queued.add(other)
                pending.append(other)
    return normalize(active.values()), tuple(steps)


def restore(model, steps, scope):
    model = {v: model.get(v, False) for v in scope}
    for step in reversed(steps):
        # If A is false, v must be true. The resolvent then guarantees B.
        a = any(model[abs(x)] == (x > 0) for x in step.positive if x != step.variable)
        model[step.variable] = not a
    return model


def capacity_groups(cnf: CNF) -> tuple[tuple[int, ...], ...]:
    """Use complete conflict components as capacity-one groups.

    Non-complete components conservatively become singleton groups. This is
    polynomial and does not assume a maximum-clique oracle.
    """
    graph = {v: set() for v in variables(cnf)}
    for clause in cnf:
        if len(clause) == 2 and all(x < 0 for x in clause):
            a, b = (-x for x in clause)
            graph[a].add(b)
            graph[b].add(a)
    unseen, groups = set(graph), []
    for first in sorted(graph):
        if first not in unseen:
            continue
        unseen.remove(first)
        component, pending = {first}, [first]
        while pending:
            for other in graph[pending.pop()] & unseen:
                unseen.remove(other)
                component.add(other)
                pending.append(other)
        ordered = tuple(sorted(component))
        if all(len(graph[v]) == len(component) - 1 for v in component):
            groups.append(ordered)
        else:
            groups.extend((v,) for v in ordered)
    return tuple(groups)


def match_requirements(edges):
    """Augmenting paths; return a full matching or a deficient Hall subset."""
    left_match, right_match = {}, {}
    for start in range(len(edges)):
        pending, reached = deque([start]), {start}
        predecessor = {}
        free = None
        while pending and free is None:
            left = pending.popleft()
            for right in edges[left]:
                if right in predecessor:
                    continue
                predecessor[right] = left
                if right not in right_match:
                    free = right
                    break
                other = right_match[right]
                if other not in reached:
                    reached.add(other)
                    pending.append(other)
        if free is None:
            return None, tuple(sorted(reached))
        right = free
        while True:
            left = predecessor[right]
            previous = left_match.get(left)
            left_match[left], right_match[right] = right, left
            if previous is None:
                break
            right = previous
    return left_match, ()


def check_certificate(cnf: CNF, certificate: HallCertificate) -> bool:
    """Independent replay of the proof; does not call the extractor or matcher."""
    clauses = {frozenset(c) for c in normalize(cnf)}
    occurrences = defaultdict(set)
    for clause in clauses:
        for literal in clause:
            occurrences[literal].add(clause)
    for step in certificate.eliminations:
        v = step.variable
        positive, negative = frozenset(step.positive), frozenset(step.negative)
        if v <= 0 or positive == negative or v not in positive or -v not in negative:
            return False
        if occurrences[v] != {positive}:
            return False
        if occurrences[-v] != {negative}:
            return False
        for parent in (positive, negative):
            clauses.remove(parent)
            for literal in parent:
                occurrences[literal].remove(parent)
        resolvent = (positive - {v}) | (negative - {-v})
        if not any(-x in resolvent for x in resolvent) and resolvent not in clauses:
            clauses.add(resolvent)
            for literal in resolvent:
                occurrences[literal].add(resolvent)
    owner = {}
    for i, group in enumerate(certificate.groups):
        if not group or len(group) != len(set(group)):
            return False
        for v in group:
            if v <= 0 or v in owner:
                return False
            owner[v] = i
        if any(frozenset((-a, -b)) not in clauses for a, b in combinations(group, 2)):
            return False
    used = set()
    for row in certificate.requirements:
        if frozenset(row) not in clauses or len(row) != len(set(row)):
            return False
        if any(v <= 0 or v not in owner or v in used for v in row):
            return False
        used.update(row)
    subset = certificate.deficient_rows
    if len(subset) != len(set(subset)) or any(i < 0 or i >= len(certificate.requirements) for i in subset):
        return False
    neighbors = {owner[v] for i in subset for v in certificate.requirements[i]}
    return len(subset) > len(neighbors)


def derive(cnf: CNF) -> Result:
    cnf = normalize(cnf)
    reduced, steps = project_links(cnf)
    groups = capacity_groups(reduced)
    owner = {v: i for i, group in enumerate(groups) for v in group}
    used, rows = set(), []
    for clause in sorted(reduced, key=lambda c: (len(c), c)):
        if all(x > 0 for x in clause) and not used.intersection(clause):
            rows.append(clause)
            used.update(clause)
    edges = [tuple(sorted({owner[v] for v in row})) for row in rows]
    matching, deficient = match_requirements(edges)
    metrics = dict(eliminated=len(steps), requirements=len(rows), slots=len(groups))
    if matching is None:
        certificate = HallCertificate(steps, tuple(rows), groups, deficient)
        if not check_certificate(cnf, certificate):
            raise AssertionError("Invalid capacity certificate")
        return Result("UNSAT", None, certificate, **metrics)
    model = {v: False for v in variables(reduced)}
    for left, right in matching.items():
        chosen = next(v for v in rows[left] if owner[v] == right)
        model[chosen] = True
    model = restore(model, steps, variables(cnf))
    if evaluate(cnf, model):
        return Result("SAT", model, None, **metrics)
    return Result("UNKNOWN", None, None, **metrics)
