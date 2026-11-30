"""Exact CNF semantics and structural decomposition; literals use DIMACS IDs."""
from __future__ import annotations

from collections import defaultdict
from pathlib import Path

Clause = tuple[int, ...]
CNF = tuple[Clause, ...]


def normalize(clauses) -> CNF:
    result = set()
    for clause in clauses:
        literals = set(clause)
        if any(type(x) is not int or x == 0 for x in literals):
            raise ValueError("Literals must be nonzero integers")
        if any(-x in literals for x in literals):
            continue
        if not literals:
            return ((),)
        result.add(tuple(sorted(literals, key=lambda x: (abs(x), x))))
    return tuple(sorted(result))


def variables(cnf: CNF) -> tuple[int, ...]:
    return tuple(sorted({abs(x) for clause in cnf for x in clause}))


def evaluate(cnf: CNF, assignment: dict[int, bool]) -> bool:
    return all(any(assignment[abs(x)] == (x > 0) for x in clause) for clause in cnf)


def restrict(cnf: CNF, assignment: dict[int, bool]) -> CNF:
    result = []
    for clause in cnf:
        remaining = []
        for literal in clause:
            variable = abs(literal)
            if variable not in assignment:
                remaining.append(literal)
            elif assignment[variable] == (literal > 0):
                break
        else:
            if not remaining:
                return ((),)
            result.append(tuple(remaining))
    return normalize(result)


def local_form(cnf: CNF) -> tuple[CNF, tuple[int, ...]]:
    """Only rename variables; signs and incidences remain part of the form."""
    owners = variables(cnf)
    to_local = {owner: local for local, owner in enumerate(owners, 1)}
    form = normalize(tuple(to_local[abs(x)] * (1 if x > 0 else -1) for x in clause)
                     for clause in cnf)
    return form, owners


def components(cnf: CNF) -> list[CNF]:
    """Split only when the clauses have disjoint variable sets."""
    parent = {v: v for v in variables(cnf)}

    def root(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    for clause in cnf:
        if not clause:
            return [((),)]
        anchor = abs(clause[0])
        for literal in clause[1:]:
            parent[root(abs(literal))] = root(anchor)
    grouped = defaultdict(list)
    for clause in cnf:
        grouped[root(abs(clause[0]))].append(clause)
    return [tuple(part) for part in grouped.values()]


def read_dimacs(path: Path) -> tuple[CNF, int]:
    header = None
    clauses, pending = [], []
    for line in path.read_text().splitlines():
        line = line.strip()
        if not line or line.startswith("c"):
            continue
        if line.startswith("p"):
            fields = line.split()
            if header is not None or len(fields) != 4 or fields[:2] != ["p", "cnf"]:
                raise ValueError("Expected one 'p cnf VARIABLES CLAUSES' header")
            header = tuple(map(int, fields[2:]))
            continue
        for token in line.split():
            literal = int(token)
            if literal == 0:
                clauses.append(tuple(pending))
                pending = []
            else:
                pending.append(literal)
    if header is None or min(header) < 0 or pending or len(clauses) != header[1]:
        raise ValueError("Invalid DIMACS header, clause count, or terminator")
    if any(abs(x) > header[0] for clause in clauses for x in clause):
        raise ValueError("Literal exceeds declared variable count")
    return normalize(clauses), header[0]


def write_dimacs(path: Path, cnf: CNF):
    maximum = max(variables(cnf), default=0)
    path.write_text(f"p cnf {maximum} {len(cnf)}\n" +
                    "".join(" ".join(map(str, clause)) + " 0\n" for clause in cnf))
