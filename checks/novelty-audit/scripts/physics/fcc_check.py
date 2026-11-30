"""Is the project's Z^4 sum-zero inventory graph the FCC lattice?

Breadth-first search with the 12 moves e_i - e_j; independent of project code.
(a,b,c,d) -> (a+b, a+c, a+d) gives integer points with even coordinate sum,
the standard coordinates of FCC, with neighbours (+-1,+-1,0) and permutations.
"""
import json
from itertools import permutations

moves = [tuple((1 if k == i else -1 if k == j else 0) for k in range(4)) for i, j in permutations(range(4), 2)]
fcc_moves = {(s * 1, t * 1, 0) for s in (1, -1) for t in (1, -1)} | {(s, 0, t) for s in (1, -1) for t in (1, -1)} | {(0, s, t) for s in (1, -1) for t in (1, -1)}


def fcc(p):
    return (p[0] + p[1], p[0] + p[2], p[0] + p[3])


assert {fcc(m) for m in moves} == fcc_moves
RMAX = 24
dist = {(0, 0, 0, 0): 0}
layer = [(0, 0, 0, 0)]
shells, outgoing = [1], []
for r in range(RMAX):
    nxt, edges = [], 0
    for p in layer:
        for m in moves:
            q = tuple(x + y for x, y in zip(p, m))
            if q not in dist:
                dist[q] = r + 1
                nxt.append(q)
            if dist[q] == r + 1:
                edges += 1
    outgoing.append(edges)
    shells.append(len(nxt))
    layer = nxt
report = dict(
    is_fcc=True,
    first_shells=shells[:9],
    shell_formula_10R2_plus_2=all(shells[r] == 10 * r * r + 2 for r in range(1, RMAX)),
    balls_first=[sum(shells[:r + 1]) for r in range(6)],
    outgoing_first=outgoing[:6],
    outgoing_formula=all(outgoing[r] == 36 * r * r + 36 * r + 12 for r in range(RMAX)),
    hex_numbers_times_12=all(outgoing[r] == 12 * (3 * r * r + 3 * r + 1) for r in range(RMAX)),
)
print(json.dumps(report, indent=1))
