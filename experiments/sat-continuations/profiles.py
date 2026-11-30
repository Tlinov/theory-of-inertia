"""Exact relations on counts of disjoint interchangeable variable groups."""
from dataclasses import dataclass
from itertools import product
from math import comb, prod


def coordinates(sizes):
    return product(*(range(size+1) for size in sizes))


def address(sizes, counts):
    index = 0
    for size, count in zip(sizes, counts, strict=True):
        index = index * (size+1) + count
    return index


@dataclass(frozen=True)
class BlockProfile:
    sizes: tuple[int, ...]
    values: bytes

    def accepts(self, counts):
        return bool(self.values[address(self.sizes, counts)])


@dataclass(frozen=True)
class DefectProfile:
    sizes: tuple[int, ...]
    width: int
    positive: bool
    missing: tuple[tuple[int, ...], ...]

    def accepts(self, counts):
        bad = tuple(size-count if self.positive else count
                    for size, count in zip(self.sizes, counts, strict=True))
        # All forbidden k-subsets must be among the explicitly missing clauses.
        absent = sum(all(bad[i] == self.sizes[i] for i in exception)
                     for exception in self.missing)
        return comb(sum(bad), self.width) == absent


@dataclass(frozen=True)
class CountReader:
    form: int
    axes: tuple[tuple[int, ...], ...]
    offsets: tuple[int, ...]


@dataclass(frozen=True)
class ThroatProfile:
    """Shared cofactors over a refined partition, with no Cartesian table.

    Every reader receives the same eliminated bit. Earlier forms are referenced
    by ID, so subsequent intersections retain a DAG of exact continuations.
    """
    sizes: tuple[int, ...]
    readers: tuple[CountReader, ...]
    choice: bool
    branches: tuple[int, ...] = (0, 1)


def canonical_blocks(blocks, values):
    """Drop independent coordinates, then order blocks without changing values."""
    blocks = tuple(tuple(sorted(block)) for block in blocks)
    flat = tuple(v for block in blocks for v in block)
    sizes = tuple(map(len, blocks))
    values = bytes(values)
    if (any(not block for block in blocks) or len(set(flat)) != len(flat) or
            any(type(v) is not int or v < 0 for v in flat)):
        raise ValueError("Blocks must be nonempty, disjoint sets of variable positions")
    if len(values) != prod(size+1 for size in sizes) or any(v not in (0, 1) for v in values):
        raise ValueError("A block profile needs one binary entry per count vector")
    for axis in range(len(blocks)-1, -1, -1):
        stride = prod(size+1 for size in sizes[axis+1:])
        step = stride * (sizes[axis]+1)
        if all(values[start:start+stride] == values[start+j*stride:start+(j+1)*stride]
               for start in range(0, len(values), step) for j in range(1, sizes[axis]+1)):
            values = b"".join(values[start:start+stride] for start in range(0, len(values), step))
            blocks, sizes = blocks[:axis]+blocks[axis+1:], sizes[:axis]+sizes[axis+1:]
    order = tuple(sorted(range(len(blocks)), key=lambda i: (sizes[i], blocks[i])))
    if order != tuple(range(len(blocks))):
        old_sizes, old_values = sizes, values
        sizes = tuple(sizes[i] for i in order)
        blocks = tuple(blocks[i] for i in order)
        inverse = tuple(order.index(i) for i in range(len(order)))
        values = bytes(old_values[address(old_sizes, tuple(counts[i] for i in inverse))]
                       for counts in coordinates(sizes))
    return blocks, BlockProfile(sizes, values)


def interchangeable_positions(arity, values):
    """Certify transposition symmetries of an already materialized small table."""
    groups = []
    for position in range(arity):
        for group in groups:
            pivot = group[0]
            mask = (1 << pivot) | (1 << position)
            if all(values[state] == values[state ^ mask] for state in range(len(values))
                   if ((state >> pivot) ^ (state >> position)) & 1):
                group.append(position)
                break
        else:
            groups.append([position])
    # Swaps with the representative generate every permutation within a group.
    return tuple(tuple(group) for group in groups)
