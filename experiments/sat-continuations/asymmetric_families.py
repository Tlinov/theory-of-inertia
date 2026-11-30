"""Explicit ternary relations with three distinct coordinate roles."""
from itertools import permutations, product
import random

from cnf import evaluate, normalize


def relation(a, b, c):
    # Forbidden tuples: 001, 010, 101. All six coordinates permutations differ.
    return normalize(((a, b, -c), (a, -b, c), (-a, b, -c)))


def coordinate_symmetries():
    clauses = relation(1, 2, 3)
    return tuple(order for order in permutations(range(3)) if all(
        evaluate(clauses, dict(zip((1, 2, 3), bits))) ==
        evaluate(clauses, dict(zip((1, 2, 3), (bits[i] for i in order))))
        for bits in product((False, True), repeat=3)))


def shared_pivot(size, seed=19):
    """Irregularly bound, overlapping triples sharing a single eliminated pivot."""
    if size < 4:
        raise ValueError("At least four peripheral variables are required")
    rng = random.Random(seed)
    owners = list(range(2, size+2))
    rng.shuffle(owners)
    clauses, triples = [], []
    for i, a in enumerate(owners):
        b = owners[(i+1) % size]
        triple = [1, a, b]
        rng.shuffle(triple)
        triples.append(tuple(triple))
        clauses.extend(relation(*triple))
    return normalize(clauses), tuple(range(2, size+2)), tuple(triples)
