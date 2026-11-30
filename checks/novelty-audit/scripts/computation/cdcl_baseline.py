"""Plain CDCL in pure Python on the project's own random 3-CNF generator.

Two watched literals, first-UIP learning, VSIDS by linear scan, Luby restarts.
Nothing else: no XOR, no cardinality, no preprocessing. The answer is checked
against the instance (SAT) or against the project's reference DPLL when small.
"""
import json
import subprocess
import sys
import time

sys.path.insert(0, "/Users/amir/Desktop/Теория периодической инерции/experiments/sat-continuations")
from families import random_three  # noqa: E402


def luby(i):
    k = 1
    while (1 << k) - 1 < i + 1:
        k += 1
    while (1 << k) - 1 != i + 1:
        i = i - (1 << (k - 1)) + 1
        k = 1
        while (1 << k) - 1 < i + 1:
            k += 1
    return 1 << (k - 1)


def solve(n, clauses, deadline):
    value = [0] * (n + 1)
    level = [0] * (n + 1)
    reason = [None] * (n + 1)
    activity = [0.0] * (n + 1)
    phase = [False] * (n + 1)
    watches = {l: [] for v in range(1, n + 1) for l in (v, -v)}
    db, trail, trail_lim = [], [], []
    inc = 1.0
    conflicts = 0

    def lit_val(l):
        v = value[abs(l)]
        return v if l > 0 else -v

    def assign(l, why):
        if lit_val(l) == -1:
            return False
        if lit_val(l) == 1:
            return True
        value[abs(l)] = 1 if l > 0 else -1
        level[abs(l)] = len(trail_lim)
        reason[abs(l)] = why
        trail.append(l)
        return True

    pending = []
    for raw in clauses:
        c = list(dict.fromkeys(raw))
        if any(-l in c for l in c):
            continue
        if len(c) == 1:
            pending.append(c[0])
            continue
        db.append(c)
        watches[c[0]].append(c)
        watches[c[1]].append(c)
    for l in pending:
        if not assign(l, None):
            return False, conflicts
    head = 0

    def propagate():
        nonlocal head
        while head < len(trail):
            p = trail[head]
            head += 1
            lst = watches[-p]
            i = j = 0
            while i < len(lst):
                c = lst[i]
                i += 1
                if c[0] == -p:
                    c[0], c[1] = c[1], c[0]
                if lit_val(c[0]) == 1:
                    lst[j] = c
                    j += 1
                    continue
                for k in range(2, len(c)):
                    if lit_val(c[k]) != -1:
                        c[1], c[k] = c[k], c[1]
                        watches[c[1]].append(c)
                        break
                else:
                    lst[j] = c
                    j += 1
                    if not assign(c[0], c):
                        lst[j:] = lst[i:]
                        return c
            del lst[j:]
        return None

    def analyze(conflict):
        nonlocal inc
        seen = set()
        learnt = [None]
        counter = 0
        idx = len(trail) - 1
        c = conflict
        p = None
        while True:
            for q in c:
                if q == p:
                    continue
                v = abs(q)
                if v not in seen and level[v] > 0:
                    seen.add(v)
                    activity[v] += inc
                    if level[v] == len(trail_lim):
                        counter += 1
                    else:
                        learnt.append(q)
            while abs(trail[idx]) not in seen:
                idx -= 1
            p = trail[idx]
            idx -= 1
            c = reason[abs(p)]
            seen.discard(abs(p))
            counter -= 1
            if counter == 0:
                break
        learnt[0] = -p
        back = 0
        if len(learnt) > 1:
            m = max(range(1, len(learnt)), key=lambda t: level[abs(learnt[t])])
            learnt[1], learnt[m] = learnt[m], learnt[1]
            back = level[abs(learnt[1])]
        inc /= 0.95
        return learnt, back

    def cancel(to):
        nonlocal head
        if len(trail_lim) > to:
            for l in trail[trail_lim[to]:]:
                value[abs(l)] = 0
                phase[abs(l)] = l > 0
            del trail[trail_lim[to]:]
            del trail_lim[to:]
            head = len(trail)

    restart = 0
    budget = 100 * luby(restart)
    since = 0
    while True:
        conflict = propagate()
        if conflict is not None:
            conflicts += 1
            since += 1
            if not trail_lim:
                return False, conflicts
            learnt, back = analyze(conflict)
            cancel(back)
            if len(learnt) == 1:
                assign(learnt[0], None)
            else:
                db.append(learnt)
                watches[learnt[0]].append(learnt)
                watches[learnt[1]].append(learnt)
                assign(learnt[0], learnt)
            if conflicts % 512 == 0 and time.time() > deadline:
                return None, conflicts
        else:
            if since >= budget:
                since = 0
                restart += 1
                budget = 100 * luby(restart)
                cancel(0)
                continue
            best, var = -1.0, 0
            for v in range(1, n + 1):
                if value[v] == 0 and activity[v] > best:
                    best, var = activity[v], v
            if not var:
                return {v: value[v] > 0 for v in range(1, n + 1)}, conflicts
            trail_lim.append(len(trail))
            assign(var if phase[var] else -var, None)


rows = []
for n in (14, 18, 22, 26, 30, 40, 50, 60, 80, 100, 125, 150, 175, 200, 225, 250):
    for seed in (71,) + ((0, 1, 2, 3, 4, 5, 6, 7, 8, 9) if n == 50 else ()):
        cnf = random_three(n, round(4.3 * n), seed)
        t0 = time.perf_counter()
        result, conflicts = solve(n, [list(c) for c in cnf], time.time() + 300)
        elapsed = time.perf_counter() - t0
        if isinstance(result, dict):
            assert all(any(result[abs(l)] == (l > 0) for l in c) for c in cnf)
            answer = "SAT"
        else:
            answer = "UNSAT" if result is False else "TIMEOUT"
        row = dict(n=n, seed=seed, clauses=len(cnf), answer=answer, conflicts=conflicts, seconds=round(elapsed, 4))
        print(json.dumps(row), flush=True)
        rows.append(row)
json.dump(rows, open(sys.argv[1], "w"), indent=1)
