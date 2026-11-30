"""Exact cardinality bounds extracted from complete uniform clause families."""
from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations
from math import comb

from cnf import CNF, Clause, normalize


@dataclass(frozen=True)
class CountRange:
    lower: int
    upper: int
    parity: int | None = None

    def accepts(self, count):
        return self.lower <= count <= self.upper and (self.parity is None or count % 2 == self.parity)


@dataclass(frozen=True)
class Family:
    owners: tuple[int, ...]
    width: int
    positive: bool
    clauses: tuple[Clause, ...]

    @property
    def bound(self):
        n = len(self.owners)
        return CountRange(n - self.width + 1, n) if self.positive else CountRange(0, self.width - 1)


@dataclass(frozen=True)
class DefectiveFamily:
    owners: tuple[int, ...]
    width: int
    positive: bool
    clauses: tuple[Clause, ...]
    missing: tuple[Clause, ...]


def check_defective_family(cnf: CNF, family: DefectiveFamily) -> bool:
    """Present and missing clauses must partition the entire uniform family."""
    present, missing = set(family.clauses), set(family.missing)
    if (not missing or len(present) != len(family.clauses) or
            len(missing) != len(family.missing) or present & missing or
            not present <= set(cnf)):
        return False
    complete = Family(family.owners, family.width, family.positive,
                      family.clauses + family.missing)
    return check_family(tuple(present | missing), complete)


def check_family(cnf: CNF, family: Family) -> bool:
    """Check the actual clauses and exact subset count, without trusting extraction."""
    scope = set(family.owners)
    if len(scope) != len(family.owners) or any(type(v) is not int or v <= 0 for v in scope):
        return False
    if not 1 <= family.width <= len(scope):
        return False
    clauses = set(family.clauses)
    if len(clauses) != len(family.clauses) or len(clauses) != comb(len(scope), family.width):
        return False
    available = set(cnf)
    for clause in clauses:
        if clause not in available or len(clause) != family.width:
            return False
        if len({abs(x) for x in clause}) != family.width:
            return False
        if any(abs(x) not in scope or (x > 0) != family.positive for x in clause):
            return False
    return True


def check_conflict(cnf: CNF, families: tuple[Family, ...]) -> bool:
    """Independent UNSAT check: certified bounds on identical owners conflict."""
    grouped = defaultdict(list)
    for family in families:
        if not check_family(cnf, family):
            return False
        grouped[tuple(sorted(family.owners))].append(family.bound)
    return any(max(b.lower for b in group) > min(b.upper for b in group)
               for group in grouped.values())


def uniform_components(cnf):
    """Connected components within each sign/width bucket; no clique search."""
    buckets = defaultdict(list)
    for clause in cnf:
        if clause and (all(x > 0 for x in clause) or all(x < 0 for x in clause)):
            buckets[(clause[0] > 0, len(clause))].append(clause)
    for (positive, width), clauses in buckets.items():
        parent = {abs(v): abs(v) for clause in clauses for v in clause}

        def root(v):
            while parent[v] != v:
                parent[v] = parent[parent[v]]
                v = parent[v]
            return v

        for clause in clauses:
            first = abs(clause[0])
            for literal in clause[1:]:
                parent[root(abs(literal))] = root(first)
        components = defaultdict(list)
        for clause in clauses:
            components[root(abs(clause[0]))].append(clause)
        for members in components.values():
            owners = tuple(sorted({abs(x) for clause in members for x in clause}))
            yield owners, width, positive, tuple(members)


def extract_families(cnf: CNF) -> tuple[CNF, tuple[Family, ...]]:
    """Recognize complete connected uniform families by their exact subset count."""
    cnf = normalize(cnf)
    consumed, families = set(), []
    for owners, width, positive, members in uniform_components(cnf):
        if len(owners) <= width or len(members) != comb(len(owners), width):
            continue
        family = Family(owners, width, positive, members)
        if not check_family(cnf, family):
            raise AssertionError("Invalid complete-family certificate")
        consumed.update(members)
        families.append(family)
    return tuple(c for c in cnf if c not in consumed), tuple(families)


def extract_defective_families(cnf: CNF, max_missing: int):
    """Only enumerate a complement after proving its size is within the budget.

    Thus enumeration visits at most len(present)+max_missing subsets per
    accepted component, including for clauses whose width is part of the input.
    """
    if type(max_missing) is not int or max_missing < 0:
        raise ValueError("The missing-clause budget must be a nonnegative integer")
    cnf = normalize(cnf)
    consumed, families = set(), []
    if not max_missing:
        return cnf, ()
    for owners, width, positive, members in uniform_components(cnf):
        deficit = comb(len(owners), width) - len(members)
        if not 1 <= deficit <= max_missing:
            continue
        present = set(members)
        sign = 1 if positive else -1
        missing = tuple(clause for group in combinations(owners, width)
                        if (clause := tuple(sign*v for v in group)) not in present)
        family = DefectiveFamily(owners, width, positive, members, missing)
        if not check_defective_family(cnf, family):
            raise AssertionError("Invalid missing-clause certificate")
        consumed.update(members)
        families.append(family)
    return tuple(c for c in cnf if c not in consumed), tuple(families)
