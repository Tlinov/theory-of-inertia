"""Deterministic families; generation costs are reported separately by the runner."""
from itertools import combinations, product
import random

from cnf import normalize


def equality(pairs, strict_three=False):
    clauses = []
    for i in range(1, pairs + 1):
        x, y, z = i, pairs + i, 2 * pairs + i
        pair = [(-x, y), (x, -y)]
        if strict_three:
            clauses.extend(c + (sign * z,) for c in pair for sign in (-1, 1))
        else:
            clauses.extend(pair)
    return normalize(clauses)


def random_three(variables, clauses, seed):
    rng = random.Random(seed)
    return normalize(tuple(v * rng.choice((-1, 1)) for v in rng.sample(range(1, variables + 1), 3))
                     for _ in range(clauses))


def cubic_graph(vertices, seed):
    if vertices < 4 or vertices % 2:
        raise ValueError("A cubic graph needs an even vertex count >= 4")
    rng = random.Random(seed)
    for _ in range(10000):
        edges = set()
        for _ in range(3):
            permutation = list(range(vertices))
            rng.shuffle(permutation)
            edges.update(tuple(sorted(permutation[i:i + 2])) for i in range(0, vertices, 2))
        if len(edges) != 3 * vertices // 2:
            continue
        neighbors = [set() for _ in range(vertices)]
        for u, v in edges:
            neighbors[u].add(v)
            neighbors[v].add(u)
        reached, pending = {0}, [0]
        while pending:
            for v in neighbors[pending.pop()] - reached:
                reached.add(v)
                pending.append(v)
        if len(reached) == vertices:
            return sorted(edges)
    raise RuntimeError("Graph generator exhausted its explicit attempt bound")


def tseitin(vertices, seed, unsat=True):
    """Each edge participates twice; odd total charge is a certified contradiction."""
    edges = cubic_graph(vertices, seed)
    incident = [[] for _ in range(vertices)]
    for variable, (u, v) in enumerate(edges, 1):
        incident[u].append(variable)
        incident[v].append(variable)
    assert all(len(scope) == 3 for scope in incident)
    clauses = []
    for vertex, scope in enumerate(incident):
        charge = int(unsat and vertex == 0)
        for bits in product((False, True), repeat=3):
            if sum(bits) % 2 != charge:
                clauses.append(tuple(-v if bit else v for v, bit in zip(scope, bits)))
    return normalize(clauses)


def pigeonhole(pigeons):
    holes = pigeons - 1
    variable = lambda pigeon, hole: 1 + pigeon * holes + hole
    clauses = [tuple(variable(p, h) for h in range(holes)) for p in range(pigeons)]
    for hole in range(holes):
        clauses.extend((-variable(p, hole), -variable(q, hole)) for p, q in combinations(range(pigeons), 2))
    next_variable = pigeons * holes + 1
    three = []
    for clause in clauses:
        remainder = list(clause)
        while len(remainder) > 3:
            auxiliary = next_variable
            next_variable += 1
            three.append((remainder[0], remainder[1], auxiliary))
            remainder = [-auxiliary] + remainder[2:]
        three.append(tuple(remainder))
    return normalize(three)
