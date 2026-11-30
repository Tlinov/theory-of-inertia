"""The project's tree benchmark, computed by textbook tree DP.

Same phase word and same DFS tree as experiment.py. Exact arithmetic in Z[zeta8].
No continuation machinery: postorder over children, two amplitudes per node.
Result compared with what calc returns on the same input.
"""
import json
import random
import subprocess
import sys
import time
from pathlib import Path

sys.setrecursionlimit(2000000)
sys.set_int_max_str_digits(0)


def phases(n, seed=19):
    rng = random.Random(seed)
    return tuple(rng.choice((1, 3, 5, 7)) for _ in range(n))


def depth_first_tree(size):
    # Same balanced shape as experiment.depth_first_tree (checked against stored rows below).
    parents = []

    def build(parent, count):
        here = 0 if parent is None else len(parents) + 1
        if parent is not None:
            parents.append(parent)
        rest = count - 1
        if rest:
            build(here, rest // 2)
            build(here, rest - rest // 2)

    build(None, size)
    return tuple(parents)


def mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return (a*e - b*h - c*g - d*f, a*f + b*e - c*h - d*g, a*g + b*f + c*e - d*h, a*h + b*g + c*f + d*e)


def turn(x, k):
    for _ in range(k % 8):
        x = (-x[3], x[0], x[1], x[2])
    return x


def add(x, y):
    return tuple(p + q for p, q in zip(x, y))


def sub(x, y):
    return tuple(p - q for p, q in zip(x, y))


def amplitude(values, parents):
    n = len(values)
    u = [(1, 0, 0, 0)] * n
    v = [turn((1, 0, 0, 0), k) for k in values]
    for child in range(n - 1, 0, -1):  # DFS numbering: children after parents
        p = parents[child - 1]
        s, d = add(u[child], v[child]), sub(u[child], v[child])
        u[p], v[p] = mul(u[p], s), mul(v[p], d)
    return add(u[0], v[0])


stored = json.load(open(sys.argv[1]))
report = dict(rows=[])
for row in stored["rows"]:
    n = row["qubits"]
    values, parents = phases(n), depth_first_tree(n)
    assert list(values) == row["phase_word"], "phase word differs"
    assert list(parents) == row["parents"], "tree differs"
    best = min(
        (lambda t0: (amplitude(values, parents), time.perf_counter() - t0))(time.perf_counter())[1]
        for _ in range(5)
    )
    coeffs = amplitude(values, parents)
    report["rows"].append(dict(
        qubits=n,
        tree_dp_python_exact_seconds=best,
        calc_median_seconds=row["calc_median_seconds"],
        aer_mps_median_seconds=row["aer_mps_median_seconds"],
        calc_over_dp=round(row["calc_median_seconds"] / best),
        mps_over_dp=round(row["aer_mps_median_seconds"] / best),
        exact_coefficient_bits=max(abs(c).bit_length() for c in coeffs),
        stored_coefficient_bits=row["exact_coefficient_bits"],
        coefficients=[str(c) for c in coeffs] if n <= 63 else None,
    ))

for n in (1023, 4095, 16383, 65535, 131071, 1048575):
    values, parents = phases(n), depth_first_tree(n)
    t0 = time.perf_counter()
    coeffs = amplitude(values, parents)
    report["rows"].append(dict(
        qubits=n,
        tree_dp_python_exact_seconds=time.perf_counter() - t0,
        exact_coefficient_bits=max(abs(c).bit_length() for c in coeffs),
    ))
    if time.perf_counter() - t0 > 60:
        break
print(json.dumps(report, indent=1))
