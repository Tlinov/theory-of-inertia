"""Refine overlapping count partitions and eliminate one shared Boolean choice."""
from dataclasses import dataclass
from math import prod

from profiles import CountReader, coordinates


@dataclass(frozen=True)
class Plan:
    blocks: tuple[tuple[int, ...], ...]
    states: int
    width: int

    @property
    def compresses(self):
        return self.states < 1 << (self.width-1)


def plan(forms, variable, bucket):
    partitions = [forms.partition(factor) for factor in bucket]
    labels = [{v: i for i, block in enumerate(parts) for v in block} for parts in partitions]
    scope = {v for factor in bucket for v in factor.owners} - {variable}
    groups = {}
    for v in sorted(scope):
        signature = tuple(label.get(v, -1) for label in labels)
        groups.setdefault(signature, []).append(v)
    blocks = tuple(tuple(group) for group in groups.values())
    return Plan(blocks, prod(len(block)+1 for block in blocks), len(scope)+1)


def readers(forms, variable, bucket, layout):
    """Return exact result/choice profiles; every factor sees the same bit."""
    regions = {v: i for i, block in enumerate(layout.blocks) for v in block}
    readers = []
    for factor in bucket:
        parts = forms.partition(factor)
        bindings = tuple(tuple(sorted({regions[v] for v in part if v != variable})) for part in parts)
        offsets = tuple(variable in part for part in parts)
        readers.append(CountReader(factor.form,bindings,offsets))
    return tuple(readers)


def factorized(forms, variable, bucket, layout):
    """Keep the joint cofactors as a DAG, without enumerating the count domain."""
    inputs=readers(forms,variable,bucket,layout)
    return (forms.throat(layout.blocks,inputs),
            forms.throat(layout.blocks,inputs,choice=True))


def project(forms, variable, bucket, layout):
    inputs=readers(forms,variable,bucket,layout)
    low, high = bytearray(layout.states), bytearray(layout.states)
    for index, counts in enumerate(coordinates(tuple(map(len, layout.blocks)))):
        for bit, output in ((0, low), (1, high)):
            output[index] = all(forms.accepts_counts(form, tuple(
                sum(counts[j] for j in group) + bit*offset
                for group, offset in zip(bindings, offsets, strict=True)))
                for reader in inputs
                for form,bindings,offsets in [(forms.forms[reader.form],reader.axes,reader.offsets)])
    result = forms.blocks(layout.blocks, bytes(a or b for a, b in zip(low, high)))
    choice = forms.blocks(layout.blocks, bytes(b and not a for a, b in zip(low, high)))
    return result, choice
