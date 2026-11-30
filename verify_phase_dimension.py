#!/usr/bin/env python3
"""Exact pure-integer / exact-Fraction verification for phase-dimension-selection.md.

Zero external dependencies, zero floating-point arithmetic in any algebraic check.
Verifies:
  1. Direct spinor phase-and-polarity teleport r = (n * p) mod 2q.
  2. Three-state unsigned spins {0, +1, T - 1} mod T solving 16/16 2-input gates at T <= 3
     and 1000-input XOR at T = 2.
  3. Tower of Hanoi 4:2:1 + top-down counter-spin s_{k-1} = -s_k (mod 3) for odd & even n,
     plus exact identity between u128 ResonanceReadout doubt-gap and Sierpinski barycenter.
  4. Hypercube XOR-closure volume law 288 * V^2 == 32 * a * b * c (V^2 = a*b*c / 9),
     the disjoint-tapes CM_4 > 0 trap, and exact Gram ranks D = 2^k - 1 for k = 1..5.
  5. 3-bit bitwise Q_8 (5 gates), associative Clifford discrete groups Cl_{0,k} (k = 1..6),
     Q_8 x Z_2 isomorphism (256/256), and exact X_m^2 = (-1)^(m(m+1)/2) counts.
  6. Exact Fraction algebras Cl_{0,3} ~= H (+) H (chiral projectors E_+, E_-) and
     Cl_{0,4} ~= M_2(H) (nilpotents n_+, n_- with n_+^2 = n_-^2 = 0, (n_+ + n_-)^2 = -1).
  7. CAR fermion ladder {f, f^dag}, path matrix units E_ij, 3D Hurwitz rotor W_3 vs
     4D decoupled control U = Pi_+ + I_- (period-4 observable trajectory rank 2).
  8. Cyclic V_4 -> Q_8 derivation (2/512 cyclic antisymmetric cocycles), directed ring N=3
     uniqueness & S_16 active-branching automaton, chi_{-3} multiplicativity, minimal translatable
     3D packet (5 sites in 6 ticks, CM_4 = 96), N=9 d=2 det=48, and integer Gram squeeze.
  9. Signed zero (+0 vs -0) separating squares from trees/triangles & counter-wave work bridge,
     2^D bit-tape ceiling & non-collinearity in sqrt(d_H), N=16 approach funnel (144..0) & d=1
     hinge dimer (rank 5, det5=16), echo shell S(r)=4r^2+2, CRT, and Heisenberg (8 vs 12 vs 0).
 10. Relay period trees (T(<A,B>)=T_A+T_B, Farey mediants, period-5/8 isomers, 2*d subform refs,
     d-step fastTowerStand), ownership DAG vs cyclic interactions & confluent 3-mode cascade GC,
     rational (p+q, p-q, 4pq) scaling & generalized Lagrange <P,Q,S> deficit, and mixed-sheet CRT.
"""

from __future__ import annotations

from fractions import Fraction
import itertools
import math
import random


def require(cond: bool, msg: str = "verification failed") -> None:
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------------------
# 1. Spinor phase-and-polarity teleport r = (n * p) mod 2q
# ---------------------------------------------------------------------------

def verify_spinor_teleport() -> None:
    test_pairs = [(1, 2), (1, 3), (3, 5), (5, 7), (7, 13), (11, 17)]
    for p, q in test_pairs:
        assert math.gcd(p, q) == 1 and (p & 1) == 1
        # Step-by-step simulation over 4q steps vs O(1) mod 2q formula
        acc = 0
        polarity = -1  # starts on '-' sheet (r < q)
        for n in range(4 * q + 1):
            r = (n * p) % (2 * q)
            phase_num = r % q
            pol_formula = -1 if r < q else +1
            assert acc == phase_num, f"phase mismatch at p={p}, q={q}, n={n}"
            assert polarity == pol_formula, f"polarity mismatch at p={p}, q={q}, n={n}"
            # Advance 1 step
            acc += p
            wraps, acc = divmod(acc, q)
            if wraps & 1:
                polarity = -polarity
        # Check exact inversion at n = q (single return -> phase 0, polarity flipped)
        # and full restoration at n = 2q (double return -> phase 0, polarity restored).
        r_single = (q * p) % (2 * q)
        r_double = (2 * q * p) % (2 * q)
        assert r_single == q and (r_single % q == 0) and (r_single >= q)
        assert r_double == 0
        # Arbitrary large jump consistency: jump(n1 + n2) == compose(jump(n1), jump(n2))
        n1, n2 = 10**12 + 7, 10**12 + 19
        assert ((n1 + n2) * p) % (2 * q) == (((n1 * p) % (2 * q)) + ((n2 * p) % (2 * q))) % (2 * q)
    print("[OK] 1. Spinor teleport r = (n * p) mod 2q verified (exact phase & double-return polarity).")


# ---------------------------------------------------------------------------
# 2. Three-state unsigned spins {0, +1, T - 1} mod T
# ---------------------------------------------------------------------------

def verify_three_state_spins() -> None:
    # Exhaustive verification: every one of the 16 2-input Boolean functions is realizable
    # with unsigned ring period T <= 3 and spins s0, s1 in {0, 1, T - 1}.
    inputs = [(0, 0), (0, 1), (1, 0), (1, 1)]
    solved = 0
    for truth_mask in range(16):
        target = [(truth_mask >> idx) & 1 for idx in range(4)]
        found = False
        for T in (1, 2, 3):
            spin_set = sorted({0, 1 % T, (T - 1) % T})
            for s0 in spin_set:
                for s1 in spin_set:
                    phase_val: dict[int, int] = {}
                    ok = True
                    for (x0, x1), y in zip(inputs, target):
                        ph = (s0 * x0 + s1 * x1) % T
                        if ph in phase_val and phase_val[ph] != y:
                            ok = False
                            break
                        phase_val[ph] = y
                    if ok:
                        found = True
                        break
                if found:
                    break
            if found:
                break
        assert found, f"Boolean truth table {truth_mask:04b} failed for T <= 3"
        solved += 1
    assert solved == 16

    # 1000-input XOR at T = 2 with unit spins (3 core bits: period=2, pol_mask=0b10)
    rng = random.Random(20261129)
    for _ in range(200):
        bits = [rng.randint(0, 1) for _ in range(1000)]
        phase = sum(bits) % 2
        expected = 0
        for b in bits:
            expected ^= b
        assert phase == expected
    print("[OK] 2. Three-state spins {0, +1, T - 1} mod T solve 16/16 2-input gates (T <= 3) and 1000-bit XOR (T = 2).")


# ---------------------------------------------------------------------------
# 3. Tower of Hanoi 4:2:1 + top-down counter-spin + u128 <-> Sierpinski
# ---------------------------------------------------------------------------

def verify_hanoi_and_sierpinski() -> None:
    # 3a. Laplace roots (r - 2)(r - 1) = 0 and 4 - 1 = 3
    for r in (1, 2):
        assert r * r - 3 * r + 2 == 0
    assert 4 - 1 == 3

    # 3b. Hanoi from peg 0 to target peg 2 (or peg 1) for both odd & even n
    for n in (1, 2, 3, 4, 5, 6, 8):
        for target_peg, top_spin in ((2, -1), (1, +1)):
            # Top-down alternating spin: s_{n-1} = top_spin, s_{k-1} = -s_k (mod 3)
            spins = [0] * n
            spins[n - 1] = top_spin % 3
            for k in range(n - 1, 0, -1):
                spins[k - 1] = (-spins[k]) % 3

            # Peg stacks: index 0 is smallest disk (size 0), n-1 is largest disk
            pegs: list[list[int]] = [list(range(n - 1, -1, -1)), [], []]
            pos = [0] * n

            total_steps = (1 << n) - 1
            for step in range(1, total_steps + 1):
                # Binary carry cascade k = ctz(step)
                k = (step & -step).bit_length() - 1
                src = pos[k]
                dst = (src + spins[k]) % 3
                assert pegs[src] and pegs[src][-1] == k, f"illegal top disk at n={n}, step={step}"
                if pegs[dst]:
                    assert pegs[dst][-1] > k, f"larger onto smaller at n={n}, step={step}"
                pegs[src].pop()
                pegs[dst].append(k)
                pos[k] = dst

            assert pos == [target_peg] * n, f"Hanoi did not land on peg {target_peg} for n={n}"
            assert pegs[target_peg] == list(range(n - 1, -1, -1))

    # 3c. Exact identity: ResonanceReadout recurrence == Sierpinski barycenter
    # Vertices in 2D exact Fractions: V0=(0,0), V1=(1,0), V2=(1/2, 1)
    verts = [
        (Fraction(0), Fraction(0)),
        (Fraction(1), Fraction(0)),
        (Fraction(1, 2), Fraction(1)),
    ]
    rng = random.Random(42)
    for n in range(1, 9):
        for _ in range(30):
            choices = [rng.randint(0, 2) for _ in range(n)]
            # Recurrence P_next = n_hi * Q_lo + m_gap * P_lo with weights 2^k, gap 2^k - 1
            px, py = verts[choices[0]]
            denom = 1  # Q_1 = 2^1 - 1 = 1
            for k in range(1, n):
                vx, vy = verts[choices[k]]
                n_hi = 1 << k
                m_gap = (1 << k) - 1
                assert n_hi > m_gap  # keeps barycenter strictly outside central hole
                new_denom = n_hi + m_gap  # 2^(k+1) - 1
                px = (n_hi * vx + m_gap * px) / new_denom
                py = (n_hi * vy + m_gap * py) / new_denom
                denom = new_denom
            # Direct Sierpinski formula sum_{k=0}^{n-1} 2^k V_k / (2^n - 1)
            sx = sum((1 << k) * verts[choices[k]][0] for k in range(n)) / ((1 << n) - 1)
            sy = sum((1 << k) * verts[choices[k]][1] for k in range(n)) / ((1 << n) - 1)
            assert denom == (1 << n) - 1
            assert px == sx and py == sy
            # Central hole check (mid-triangle of V0, V1, V2 has barycentric coords < 1/2 each)
            # In our coordinates: b2 = py, b1 = px - py/2, b0 = 1 - px - py/2
            b2 = py
            b1 = px - py / 2
            b0 = 1 - px - py / 2
            assert b0 + b1 + b2 == 1
            assert max(b0, b1, b2) > Fraction(1, 2), "Point fell into forbidden central hole!"
    print("[OK] 3. Hanoi 4:2:1 + top-down counter-spin (n=1..8, odd & even) and u128 <-> Sierpinski identity verified.")


# ---------------------------------------------------------------------------
# 4. Exact hypercube volume V^2 = abc / 9 and Gram ranks D = 2^k - 1
# ---------------------------------------------------------------------------

def exact_det(mat: list[list[Fraction]]) -> Fraction:
    n = len(mat)
    a = [row[:] for row in mat]
    sign = 1
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if a[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
            sign = -sign
        pv = a[col][col]
        det *= pv
        for r in range(col + 1, n):
            if a[r][col] != 0:
                factor = a[r][col] / pv
                for c in range(col, n):
                    a[r][c] -= factor * a[col][c]
    return det * sign


def exact_rank(mat: list[list[Fraction]]) -> int:
    m = len(mat)
    n = len(mat[0])
    a = [row[:] for row in mat]
    rank = 0
    for col in range(n):
        piv = None
        for r in range(rank, m):
            if a[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        a[rank], a[piv] = a[piv], a[rank]
        pv = a[rank][col]
        for r in range(rank + 1, m):
            if a[r][col] != 0:
                factor = a[r][col] / pv
                for c in range(col, n):
                    a[r][c] -= factor * a[rank][c]
        rank += 1
    return rank


def cayley_menger_4(tapes: list[int]) -> Fraction:
    # Un-doubled Hamming distance s_ij = popcnt(b_i ^ b_j) == d_ij^2
    m = [[Fraction(0)] * 5 for _ in range(5)]
    for i in range(1, 5):
        m[0][i] = Fraction(1)
        m[i][0] = Fraction(1)
    for i in range(4):
        for j in range(4):
            m[i + 1][j + 1] = Fraction((tapes[i] ^ tapes[j]).bit_count())
    # 288 * V^2 == det(CM_4) (for 4 points in Euclidean space, det = +288 V^2)
    return exact_det(m)


def verify_hypercube_geometry() -> None:
    rng = random.Random(1337)
    mask64 = (1 << 64) - 1
    for _ in range(1000):
        u = rng.getrandbits(64)
        v = rng.getrandbits(64)
        tapes = [0, u, v, u ^ v]
        cm4 = cayley_menger_4(tapes)
        a = ((~u) & v & mask64).bit_count()
        b = (u & (~v) & mask64).bit_count()
        c = (u & v).bit_count()
        assert cm4 == Fraction(32 * a * b * c), f"CM_4={cm4} != 32*a*b*c={32*a*b*c}"
        assert cm4 / 288 == Fraction(a * b * c, 9)

    # Edge case: disjoint tapes 1, 2, 4, 8 give CM_4 = 32 > 0 despite zero co-occurrence
    assert cayley_menger_4([1, 2, 4, 8]) == Fraction(32)

    # Exact Gram ranks for balanced XOR-closure of k = 1..5 rhythms: D = 2^k - 1
    for k in range(1, 6):
        n_states = 1 << k
        # Balanced generators of length 2^k: bit j of position t is (t >> j) & 1
        gens = []
        for j in range(k):
            word = 0
            for t in range(n_states):
                if (t >> j) & 1:
                    word |= 1 << t
            gens.append(word)
        # XOR-closure of k generators
        states = []
        for mask in range(n_states):
            w = 0
            for j in range(k):
                if (mask >> j) & 1:
                    w ^= gens[j]
            states.append(w)
        # Gram matrix anchored at state 0: G_ij = (s_0i + s_0j - s_ij) / 2
        g = []
        for i in range(1, n_states):
            row = []
            s0i = (states[0] ^ states[i]).bit_count()
            for j in range(1, n_states):
                s0j = (states[0] ^ states[j]).bit_count()
                sij = (states[i] ^ states[j]).bit_count()
                row.append(Fraction(s0i + s0j - sij, 2))
            g.append(row)
        r = exact_rank(g)
        assert r == n_states - 1, f"k={k}: expected rank {n_states - 1}, got {r}"
    print("[OK] 4. Exact volume V^2 = a*b*c/9 (1000/1000), disjoint trap (CM_4=32), and Gram ranks D = 2^k - 1 (k=1..5) verified.")


# ---------------------------------------------------------------------------
# 5. Bitwise Q_8, Clifford discrete groups Cl_{0,k} (k = 1..6), Q_8 x Z_2
# ---------------------------------------------------------------------------

def q8_mul(x: tuple[int, int, int], y: tuple[int, int, int]) -> tuple[int, int, int]:
    """5-gate bitwise multiplication of (-1)^s i^a j^b."""
    s, a, b = x
    t, c, d = y
    return (
        s ^ t ^ (a & c) ^ (b & d) ^ (b & c),
        a ^ c,
        b ^ d,
    )


def clifford_basis_mul(mask1: int, mask2: int, k: int) -> tuple[int, int]:
    """Exact discrete multiplication of basis blades in Cl_{0,k} (e_j^2 = -1, e_i e_j = -e_j e_i).

    Returns (sign in {-1, +1}, result_mask).
    """
    swaps = 0
    for j in range(k):
        if (mask2 >> j) & 1:
            # Count bits in mask1 strictly greater than j
            higher = mask1 >> (j + 1)
            swaps += higher.bit_count()
    # Each overlapping generator gives e_j^2 = -1
    overlaps = (mask1 & mask2).bit_count()
    sign = -1 if ((swaps + overlaps) & 1) else 1
    return sign, mask1 ^ mask2


def verify_bitwise_q8_and_clifford_groups() -> None:
    # 5a. Bitwise Q_8 check: 64/64 products against explicit table + 512/512 associativity
    # Elements: (s, a, b) -> (+1, i, j, k, -1, -i, -j, -k)
    elems = [(s, a, b) for s in (0, 1) for a in (0, 1) for b in (0, 1)]
    one = (0, 0, 0)
    neg = (1, 0, 0)
    qi = (0, 1, 0)
    qj = (0, 0, 1)
    qk = (0, 1, 1)
    assert q8_mul(qi, qi) == neg
    assert q8_mul(qj, qj) == neg
    assert q8_mul(qk, qk) == neg
    assert q8_mul(qi, qj) == qk
    assert q8_mul(qj, qi) == (1, 1, 1)  # -k
    assert q8_mul(q8_mul(qi, qj), qk) == neg

    # Match bitwise Q_8 with Cl_{0,2} basis multiplication on all 64/64 pairs
    def to_cl2(x: tuple[int, int, int]) -> tuple[int, int]:
        s, a, b = x
        return (-1 if s else 1, (b << 1) | a)

    pairs_ok = 0
    for x in elems:
        for y in elems:
            z = q8_mul(x, y)
            sx, mx = to_cl2(x)
            sy, my = to_cl2(y)
            sz, mz = clifford_basis_mul(mx, my, 2)
            assert to_cl2(z) == (sx * sy * sz, mz)
            pairs_ok += 1
    assert pairs_ok == 64

    # 5b. Associativity of discrete Cl_{0,k} groups for k = 2, 3, 4
    expected_triples = {2: 512, 3: 4096, 4: 32768}
    for k, exp_cnt in expected_triples.items():
        group = [(sgn, m) for sgn in (1, -1) for m in range(1 << k)]
        cnt = 0
        for s1, m1 in group:
            for s2, m2 in group:
                s12, m12 = clifford_basis_mul(m1, m2, k)
                s12 *= s1 * s2
                for s3, m3 in group:
                    lhs_s, lhs_m = clifford_basis_mul(m12, m3, k)
                    lhs = (s12 * s3 * lhs_s, lhs_m)
                    s23, m23 = clifford_basis_mul(m2, m3, k)
                    rhs_s, rhs_m = clifford_basis_mul(m1, m23, k)
                    rhs = (s1 * s2 * s3 * s23 * rhs_s, rhs_m)
                    assert lhs == rhs
                    cnt += 1
        assert cnt == exp_cnt

    # 5c. Exact isomorphism Cl_{0,3} discrete group ~= Q_8 x Z_2 on all 256/256 pairs
    # Map (q in Q_8, z in {0, 1}) -> q * P^z where P = e0*e1*e2 (mask 0b111, P^2 = +1, central)
    def phi(q: tuple[int, int, int], z: int) -> tuple[int, int]:
        sq, mq = to_cl2(q)
        if z == 0:
            return (sq, mq)
        sp, mp = clifford_basis_mul(mq, 0b111, 3)
        return (sq * sp, mp)

    q8_z2 = [(q, z) for q in elems for z in (0, 1)]
    images = {phi(q, z) for q, z in q8_z2}
    assert len(images) == 16  # bijection
    iso_pairs = 0
    for q1, z1 in q8_z2:
        for q2, z2 in q8_z2:
            lhs = phi(q8_mul(q1, q2), z1 ^ z2)
            s1, m1 = phi(q1, z1)
            s2, m2 = phi(q2, z2)
            s12, m12 = clifford_basis_mul(m1, m2, 3)
            rhs = (s1 * s2 * s12, m12)
            assert lhs == rhs
            iso_pairs += 1
    assert iso_pairs == 256

    # 5d. Exact mod-4 square law X_m^2 = (-1)^(m(m+1)/2) for k = 1..6
    expected_counts = {
        1: (1, 0),
        2: (3, 0),
        3: (6, 1),
        4: (10, 5),
        5: (16, 15),
        6: (28, 35),
    }
    for k, (exp_neg, exp_pos) in expected_counts.items():
        neg_cnt = 0
        pos_cnt = 0
        for mask in range(1, 1 << k):
            sq_sign, sq_mask = clifford_basis_mul(mask, mask, k)
            assert sq_mask == 0
            m = mask.bit_count()
            formula_sign = -1 if ((m * (m + 1) // 2) & 1) else 1
            assert sq_sign == formula_sign
            assert (sq_sign == -1) == ((m & 3) in (1, 2))
            if sq_sign == -1:
                neg_cnt += 1
            else:
                pos_cnt += 1
        assert (neg_cnt, pos_cnt) == (exp_neg, exp_pos)
    print("[OK] 5. Bitwise Q_8 (64/64), Cl_{0,2..4} associativity, Q_8 x Z_2 (256/256), and X_m^2 law (k=1..6) verified.")


# ---------------------------------------------------------------------------
# 6. Full exact-Fraction algebras Cl_{0,3} ~= H (+) H and Cl_{0,4} ~= M_2(H)
# ---------------------------------------------------------------------------

class ClAlgebra:
    """Exact rational Clifford algebra Cl_{0,k} over Fraction."""

    def __init__(self, k: int) -> None:
        self.k = k
        self.dim = 1 << k

    def zero(self) -> list[Fraction]:
        return [Fraction(0)] * self.dim

    def scalar(self, val: int | Fraction) -> list[Fraction]:
        v = self.zero()
        v[0] = Fraction(val)
        return v

    def basis(self, mask: int, coeff: int | Fraction = 1) -> list[Fraction]:
        v = self.zero()
        v[mask] = Fraction(coeff)
        return v

    def add(self, a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
        return [x + y for x, y in zip(a, b)]

    def sub(self, a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
        return [x - y for x, y in zip(a, b)]

    def scale(self, a: list[Fraction], c: int | Fraction) -> list[Fraction]:
        fc = Fraction(c)
        return [x * fc for x in a]

    def mul(self, a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
        out = self.zero()
        for m1, c1 in enumerate(a):
            if c1 == 0:
                continue
            for m2, c2 in enumerate(b):
                if c2 == 0:
                    continue
                sgn, m = clifford_basis_mul(m1, m2, self.k)
                out[m] += sgn * c1 * c2
        return out


def verify_chiral_split_and_nilpotent_recovery() -> None:
    # 6a. Cl_{0,3} ~= H (+) H
    cl3 = ClAlgebra(3)
    one3 = cl3.scalar(1)
    zero3 = cl3.zero()
    A, B, C = cl3.basis(0b001), cl3.basis(0b010), cl3.basis(0b100)
    P = cl3.mul(cl3.mul(A, B), C)
    assert cl3.mul(P, P) == one3
    for G in (A, B, C):
        assert cl3.mul(P, G) == cl3.mul(G, P)
    Ep = cl3.scale(cl3.add(one3, P), Fraction(1, 2))
    Em = cl3.scale(cl3.sub(one3, P), Fraction(1, 2))
    assert cl3.mul(Ep, Ep) == Ep
    assert cl3.mul(Em, Em) == Em
    assert cl3.mul(Ep, Em) == zero3
    assert cl3.mul(Em, Ep) == zero3
    assert cl3.add(Ep, Em) == one3
    AB = cl3.mul(A, B)
    assert cl3.mul(C, Ep) == cl3.scale(cl3.mul(AB, Ep), -1)  # C = -AB on E_+
    assert cl3.mul(C, Em) == cl3.mul(AB, Em)                 # C = +AB on E_-

    # 6b. Cl_{0,4} ~= M_2(H): chiral swap + self-annihilating waves + collective recovery
    cl4 = ClAlgebra(4)
    one4 = cl4.scalar(1)
    neg4 = cl4.scalar(-1)
    zero4 = cl4.zero()
    A4, B4, C4, D4 = cl4.basis(0b0001), cl4.basis(0b0010), cl4.basis(0b0100), cl4.basis(0b1000)
    P4 = cl4.mul(cl4.mul(A4, B4), C4)
    assert cl4.mul(D4, D4) == neg4
    assert cl4.mul(D4, P4) == cl4.scale(cl4.mul(P4, D4), -1)  # DP = -PD

    Ep4 = cl4.scale(cl4.add(one4, P4), Fraction(1, 2))
    Em4 = cl4.scale(cl4.sub(one4, P4), Fraction(1, 2))
    D4_inv = cl4.scale(D4, -1)  # since D^2 = -1, D^{-1} = -D
    assert cl4.mul(cl4.mul(D4, Ep4), D4_inv) == Em4  # D E_+ D^{-1} = E_-
    assert cl4.mul(cl4.mul(D4, Em4), D4_inv) == Ep4  # D E_- D^{-1} = E_+

    np = cl4.mul(D4, Ep4)  # D(1 + P)/2
    nm = cl4.mul(D4, Em4)  # D(1 - P)/2
    assert np != zero4 and nm != zero4
    assert cl4.mul(np, np) == zero4  # n_+^2 = 0
    assert cl4.mul(nm, nm) == zero4  # n_-^2 = 0
    assert cl4.mul(np, nm) == cl4.scale(Em4, -1)  # n_+ n_- = -E_-
    assert cl4.mul(nm, np) == cl4.scale(Ep4, -1)  # n_- n_+ = -E_+
    s_np_nm = cl4.add(np, nm)
    assert s_np_nm == D4
    assert cl4.mul(s_np_nm, s_np_nm) == neg4  # (n_+ + n_-)^2 = -1
    print("[OK] 6. Cl_{0,3} ~= H (+) H chiral split and Cl_{0,4} nilpotent collective recovery verified.")


# ---------------------------------------------------------------------------
# 7. CAR fermions, Hurwitz 3D rotor W_3 vs 4D counterexample U = Pi_+ + I_-
# ---------------------------------------------------------------------------

def verify_car_hurwitz_and_counterexample_u() -> None:
    cl4 = ClAlgebra(4)
    one4 = cl4.scalar(1)
    neg4 = cl4.scalar(-1)
    zero4 = cl4.zero()
    A, B, C, D = cl4.basis(0b0001), cl4.basis(0b0010), cl4.basis(0b0100), cl4.basis(0b1000)
    AB = cl4.mul(A, B)
    BC = cl4.mul(B, C)
    CA = cl4.mul(C, A)
    CD = cl4.mul(C, D)
    ABCD = cl4.mul(AB, CD)
    P = cl4.mul(AB, C)

    # 7a. Exact CAR relations: f = n_+, f_dag = -n_-
    Ep = cl4.scale(cl4.add(one4, P), Fraction(1, 2))
    Em = cl4.scale(cl4.sub(one4, P), Fraction(1, 2))
    f = cl4.mul(D, Ep)
    f_dag = cl4.scale(cl4.mul(D, Em), -1)
    assert cl4.mul(f, f) == zero4
    assert cl4.mul(f_dag, f_dag) == zero4
    assert cl4.add(cl4.mul(f, f_dag), cl4.mul(f_dag, f)) == one4
    # Path-algebra matrix units E11=Ep, E22=Em, E21=f, E12=f_dag: E_ij E_kl = delta_jk E_il
    units = {(1, 1): Ep, (2, 2): Em, (2, 1): f, (1, 2): f_dag}
    for (i, j), e_ij in units.items():
        for (k, l), e_kl in units.items():
            prod = cl4.mul(e_ij, e_kl)
            expected = units[(i, l)] if j == k else zero4
            assert prod == expected

    # 7b. Positive 3D control: Hurwitz unit W_3 = (1 + A + B + AB) / 2 in H_Q (Cl_{0,2})
    W3 = cl4.scale(cl4.add(cl4.add(one4, A), cl4.add(B, AB)), Fraction(1, 2))
    W3_inv = cl4.scale(cl4.sub(cl4.sub(one4, A), cl4.add(B, AB)), Fraction(1, 2))
    assert cl4.mul(W3, W3_inv) == one4
    W3_3 = cl4.mul(cl4.mul(W3, W3), W3)
    assert W3_3 == neg4  # Spinor double return: W_3^3 = -1, W_3^6 = +1
    # Irreducible 3-axis cycle A -> B -> AB -> A
    assert cl4.mul(cl4.mul(W3, A), W3_inv) == B
    assert cl4.mul(cl4.mul(W3, B), W3_inv) == AB
    assert cl4.mul(cl4.mul(W3, AB), W3_inv) == A

    # 7c. Negative 4D control: U = (1 + AB)(1 + CD) / 2
    U = cl4.scale(cl4.mul(cl4.add(one4, AB), cl4.add(one4, CD)), Fraction(1, 2))
    U_inv = cl4.scale(cl4.mul(cl4.sub(one4, CD), cl4.sub(one4, AB)), Fraction(1, 2))
    assert cl4.mul(U, U_inv) == one4
    U2 = cl4.mul(U, U)
    assert U2 == ABCD
    assert cl4.mul(U2, U2) == one4  # U^4 = +1
    # Decoupled 2 + 2 orbits: A -> B -> -A -> -B, C -> D -> -C -> -D
    assert cl4.mul(cl4.mul(U, A), U_inv) == B
    assert cl4.mul(cl4.mul(U, B), U_inv) == cl4.scale(A, -1)
    assert cl4.mul(cl4.mul(U, C), U_inv) == D
    assert cl4.mul(cl4.mul(U, D), U_inv) == cl4.scale(C, -1)

    # Exact Spin(4) ~= H_+ (+) H_- split: U == Pi_+ + I_-
    Pi_p = cl4.scale(cl4.add(one4, ABCD), Fraction(1, 2))
    Pi_m = cl4.scale(cl4.sub(one4, ABCD), Fraction(1, 2))
    assert cl4.mul(Pi_p, Pi_p) == Pi_p
    assert cl4.mul(Pi_m, Pi_m) == Pi_m
    assert cl4.mul(Pi_p, Pi_m) == zero4
    I_m = cl4.mul(AB, Pi_m)
    J_m = cl4.mul(BC, Pi_m)
    K_m = cl4.mul(CA, Pi_m)
    assert cl4.mul(I_m, I_m) == cl4.scale(Pi_m, -1)
    assert cl4.mul(I_m, J_m) == K_m
    assert U == cl4.add(Pi_p, I_m)

    # Asynchronous uncoupled plane step (1 + AB)/2 decays by 2^-m without {C, D}'s sqrt(2) partner:
    half_plane = cl4.scale(cl4.add(one4, AB), Fraction(1, 2))
    assert cl4.mul(half_plane, half_plane) == cl4.scale(AB, Fraction(1, 2))

    # Algebraic anticommutator Gram rank (4) vs observable period-4 trajectory Gram rank (2):
    gens4 = [A, B, C, D]
    g_alg = []
    for x in gens4:
        row = []
        for y in gens4:
            anti = cl4.scale(cl4.add(cl4.mul(x, y), cl4.mul(y, x)), Fraction(-1, 2))
            row.append(anti[0])
        g_alg.append(row)
    assert exact_rank(g_alg) == 4

    c_mode = [Fraction(1), Fraction(0), Fraction(-1), Fraction(0)]
    s_mode = [Fraction(0), Fraction(1), Fraction(0), Fraction(-1)]
    series = [
        [1 * c_mode[t] + 0 * s_mode[t] for t in range(4)],
        [0 * c_mode[t] - 1 * s_mode[t] for t in range(4)],
        [2 * c_mode[t] + 3 * s_mode[t] for t in range(4)],
        [3 * c_mode[t] - 2 * s_mode[t] for t in range(4)],
    ]
    g_traj = [[sum(series[i][t] * series[j][t] for t in range(4)) for j in range(4)] for i in range(4)]
    assert exact_rank(g_traj) == 2
    print("[OK] 7. CAR fermions, path units E_ij, 3D Hurwitz W_3 vs 4D control U = Pi_+ + I_- (traj rank 2) verified.")


def verify_cyclic_phase_and_ring_packet() -> None:
    def require(cond: bool, msg: str = "Suite 8 verification failed") -> None:
        if not cond:
            raise RuntimeError(msg)

    # 8a. V_4 = {0, 1, 2, 3}: 6 linear orders with fixed diagonal omega(x, x) = 1 have 12/64 cocycle violations;
    #     among all 512 normalized tables, 16 are cocycles, 8 are antisymmetric cocycles, and only 2 pass
    #     assoc + antisym + Z_3, both automatically forcing omega(x, x) = 1 (Q_8)!
    v4 = [0, 1, 2, 3]
    nz = [1, 2, 3]
    for perm in itertools.permutations(nz):
        rk = {x: idx for idx, x in enumerate(perm)}

        def w_lin(x: int, y: int) -> int:
            if x == 0 or y == 0:
                return 0
            if x == y:
                return 1
            return 1 if rk[x] < rk[y] else 0

        violations = sum(
            1
            for x in v4
            for y in v4
            for z in v4
            if (w_lin(x, y) ^ w_lin(x ^ y, z)) != (w_lin(y, z) ^ w_lin(x, y ^ z))
        )
        require(violations == 12, f"expected 12 cocycle violations, got {violations}")

    cyc = {0: 0, 1: 2, 2: 3, 3: 1}
    cocycles = 0
    anti_cocycles = 0
    survivors = []
    for mask in range(512):

        def wm(x: int, y: int, m: int = mask) -> int:
            if x == 0 or y == 0:
                return 0
            return (m >> ((x - 1) * 3 + (y - 1))) & 1

        assoc = all((wm(x, y) ^ wm(x ^ y, z)) == (wm(y, z) ^ wm(x, y ^ z)) for x in v4 for y in v4 for z in v4)
        anti = all((wm(x, y) ^ wm(y, x)) == 1 for x in nz for y in nz if x != y)
        z3 = all(wm(cyc[x], cyc[y]) == wm(x, y) for x in v4 for y in v4)
        if assoc:
            cocycles += 1
        if assoc and anti:
            anti_cocycles += 1
        if assoc and anti and z3:
            survivors.append(mask)
            require(wm(1, 1) == 1 and wm(2, 2) == 1 and wm(3, 3) == 1)
    require(cocycles == 16 and anti_cocycles == 8 and len(survivors) == 2)

    # 8b. Directed ring law omega_N(x, y) = popcnt(x & rot_N^-1(y)) mod 2:
    #     N=2 degenerate, N=4 abelian on E_4, N=3 unique universal double return, S_16 automaton + active branching
    def rot_left_mask(n: int, y: int) -> int:
        if n <= 0:
            return 0
        return ((y >> 1) | ((y & 1) << (n - 1))) & ((1 << n) - 1)

    def rot_right_mask(n: int, y: int) -> int:
        if n <= 0:
            return 0
        return (((y << 1) | (y >> (n - 1))) & ((1 << n) - 1))

    def omega_ring(n: int, x: int, y: int) -> int:
        return (x & rot_left_mask(n, y)).bit_count() & 1

    require(rot_left_mask(0, 0) == 0)
    e2 = [x for x in range(4) if x.bit_count() % 2 == 0]
    require(all(omega_ring(2, x, y) == 0 for x in e2 for y in e2))
    e4 = [x for x in range(16) if x.bit_count() % 2 == 0]
    require(all((omega_ring(4, x, y) ^ omega_ring(4, y, x)) == 0 for x in e4 for y in e4))
    e3 = [x for x in range(8) if x.bit_count() % 2 == 0]
    require(all(omega_ring(3, x, x) == 1 for x in e3 if x != 0))
    for n in range(4, 13):
        witness = (1 << 0) | (1 << 2)
        require(witness.bit_count() % 2 == 0 and omega_ring(n, witness, witness) == 0)

    # S_16 automaton T_x(q, s): exact 8-element Q_8 subgroup closure + active branching nextAction(q, s):
    all_states_16 = [(q, s) for q in range(8) for s in (0, 1)]

    def t_step(x: int, st: tuple[int, int]) -> tuple[int, int]:
        q, s = st
        return (q ^ x, s ^ omega_ring(3, x, q))

    def next_action(st: tuple[int, int]) -> int:
        return 0b011 if st[1] == 1 else 0b110

    id_perm = tuple(all_states_16)
    gen_a = tuple(t_step(0b110, st) for st in all_states_16)
    gen_b = tuple(t_step(0b011, st) for st in all_states_16)
    subgroup = {id_perm}
    frontier = [id_perm]
    idx_map = {st: idx for idx, st in enumerate(all_states_16)}
    while frontier:
        cur = frontier.pop()
        for g_perm in (gen_a, gen_b):
            nxt = tuple(g_perm[idx_map[st]] for st in cur)
            if nxt not in subgroup:
                subgroup.add(nxt)
                frontier.append(nxt)
    require(len(subgroup) == 8)

    for q0 in range(8):
        for s0 in (0, 1):
            st0 = (q0, s0)
            st_ab = t_step(0b110, t_step(0b011, st0))
            st_ba = t_step(0b011, t_step(0b110, st0))
            require(st_ab[0] == st_ba[0] and st_ab[1] != st_ba[1])
            require(t_step(next_action(st_ab), st_ab)[0] != t_step(next_action(st_ba), st_ba)[0])
            st_aa = t_step(0b110, t_step(0b110, st0))
            require(st_aa == (q0, s0 ^ 1))
            require(t_step(0b110, t_step(0b110, st_aa)) == st0)

    # 8c. chi_{-3}(n) multiplicativity vs N = 5 coplanar breakdown:
    def chi3(n: int) -> int:
        return 1 if n % 3 == 1 else (-1 if n % 3 == 2 else 0)

    for m in range(25):
        for n in range(25):
            require(chi3(m * n) == chi3(m) * chi3(n))

    def lag_asym(n_ring: int, steps: int, u: int, v: int) -> int:
        ru, rv = u, v
        for _ in range(steps):
            ru = rot_left_mask(n_ring, ru)
            rv = rot_left_mask(n_ring, rv)
        return (u & rv).bit_count() - (v & ru).bit_count()

    for steps in range(18):
        require(lag_asym(3, steps, 0b011, 0b110) == chi3(steps))
    require(lag_asym(5, 1, 0b00011, 0b01100) == 1)
    require(lag_asym(5, 2, 0b00011, 0b01100) == 1)
    require(lag_asym(5, 4, 0b00011, 0b01100) == -1)

    # 8d. Minimal translatable 3D packet for N >= 7 (CM_4 = 96), global 5-site bound (N = 4..7),
    #     shifted 5-tick window impossibility (N = 7..9, all shifts k), N = 9 6x6 Gram det = 48,
    #     and exact integer Schur complement + site-wise squared residual squeeze:
    def is_even_q8_pair(n_ring: int, u: int, v: int) -> bool:
        w = u ^ v
        return (
            u.bit_count() % 2 == 0
            and v.bit_count() % 2 == 0
            and omega_ring(n_ring, u, u) == 1
            and omega_ring(n_ring, v, v) == 1
            and omega_ring(n_ring, w, w) == 1
            and (omega_ring(n_ring, u, v) ^ omega_ring(n_ring, v, u)) == 1
        )

    for n_ring in range(4, 8):
        evens = [x for x in range(1 << n_ring) if x.bit_count() % 2 == 0]
        for u in evens:
            for v in evens:
                a_cnt = (((~u) & v) & ((1 << n_ring) - 1)).bit_count()
                b_cnt = ((u & (~v)) & ((1 << n_ring) - 1)).bit_count()
                c_cnt = (u & v).bit_count()
                if is_even_q8_pair(n_ring, u, v) and a_cnt * b_cnt * c_cnt > 0:
                    require(a_cnt + b_cnt + c_cnt >= 5)

    for n_ring in range(7, 13):
        pa = (1 << 0) | (1 << 2) | (1 << 3) | (1 << 5)
        pb = (1 << 1) | (1 << 2)
        for shift in range(n_ring):
            require(is_even_q8_pair(n_ring, pa, pb))
            a_cnt = (((~pa) & pb) & ((1 << n_ring) - 1)).bit_count()
            b_cnt = ((pa & (~pb)) & ((1 << n_ring) - 1)).bit_count()
            c_cnt = (pa & pb).bit_count()
            require((a_cnt, b_cnt, c_cnt) == (1, 3, 1) and 32 * a_cnt * b_cnt * c_cnt == 96)
            pa = rot_right_mask(n_ring, pa)
            pb = rot_right_mask(n_ring, pb)

    for n_ring in range(7, 10):
        for u5 in range(32):
            if u5.bit_count() % 2 != 0:
                continue
            for v5 in range(32):
                if v5.bit_count() % 2 != 0:
                    continue
                uk, vk = u5, v5
                for _ in range(n_ring):
                    cm_pos = (
                        ((((~uk) & vk) & ((1 << n_ring) - 1)).bit_count() > 0)
                        and (((uk & (~vk)) & ((1 << n_ring) - 1)).bit_count() > 0)
                        and ((uk & vk).bit_count() > 0)
                    )
                    require(not (is_even_q8_pair(n_ring, uk, vk) and cm_pos))
                    uk = rot_right_mask(n_ring, uk)
                    vk = rot_right_mask(n_ring, vk)

    p1 = [(1 << 0) | (1 << 2) | (1 << 3) | (1 << 5), (1 << 1) | (1 << 2)]
    p1.append(p1[0] ^ p1[1])
    p2 = [((v << 2) | (v >> 7)) & 0x1FF for v in p1]
    vecs6 = p1 + p2
    g6 = [[(u & v).bit_count() for v in vecs6] for u in vecs6]

    def det_int(mat: list[list[int]]) -> int:
        sz = len(mat)
        if sz == 1:
            return mat[0][0]
        return sum(((-1) ** col) * mat[0][col] * det_int([r[:col] + r[col + 1 :] for r in mat[1:]]) for col in range(sz))

    require(det_int(g6) == 48)

    def verify_schur_and_sitewise_residual(n_bits: int, four_vecs: tuple[int, int, int, int]) -> tuple[int, int, int]:
        v0, v1, v2, v3 = four_vecs
        g4 = [[(u & v).bit_count() for v in four_vecs] for u in four_vecs]
        g3 = [row[:3] for row in g4[:3]]
        d3 = det_int(g3)
        require(d3 > 0)
        a00, a01, a02 = g3[0]
        _, a11, a12 = g3[1]
        _, _, a22 = g3[2]
        g0, g1, g2, g33 = g4[0][3], g4[1][3], g4[2][3], g4[3][3]
        c00 = a11 * a22 - a12 * a12
        c01 = -(a01 * a22 - a12 * a02)
        c02 = a01 * a12 - a11 * a02
        c11 = a00 * a22 - a02 * a02
        c12 = -(a00 * a12 - a01 * a02)
        c22 = a00 * a11 - a01 * a01
        r0 = c00 * g0 + c01 * g1 + c02 * g2
        r1 = c01 * g0 + c11 * g1 + c12 * g2
        r2 = c02 * g0 + c12 * g1 + c22 * g2
        quad = (
            c00 * g0 * g0 + c11 * g1 * g1 + c22 * g2 * g2
            + 2 * c01 * g0 * g1 + 2 * c02 * g0 * g2 + 2 * c12 * g1 * g2
        )
        schur_num = d3 * g33 - quad
        det4_val = det_int(g4)
        site_sq = sum(
            (
                (r0 if (v0 >> p) & 1 else 0)
                + (r1 if (v1 >> p) & 1 else 0)
                + (r2 if (v2 >> p) & 1 else 0)
                - (d3 if (v3 >> p) & 1 else 0)
            )
            ** 2
            for p in range(n_bits)
        )
        require(det4_val == schur_num and d3 * det4_val == site_sq)
        return d3, det4_val, site_sq

    # Non-trivial rational-span 4th vector (110, 101, 011, 111: 2 * v3 = v0 + v1 + v2 -> d3=4, det4=0, residual=0)
    # and XOR-sum p1[2] = p1[0] + p1[1] - 2*(p1[0]&p1[1]) vs escaping p2[0] (d3=12, det4=32, residual=384):
    d3_rat, det4_rat, sq_rat = verify_schur_and_sitewise_residual(9, (0b110, 0b101, 0b011, 0b111))
    require((d3_rat, det4_rat, sq_rat) == (4, 0, 0))
    d3_esc, det4_esc, sq_esc = verify_schur_and_sitewise_residual(9, (p1[0], p1[1], p1[2], p2[0]))
    require((d3_esc, det4_esc, sq_esc) == (12, 32, 384))
    print("[OK] 8. Cyclic V_4 -> Q_8, ring N=3 uniqueness, active S_16 branching, chi_{-3}, minimal 3D packet & Gram squeeze verified.")


def verify_relational_space_and_signed_zero() -> None:
    def require(cond: bool, msg: str = "Suite 9 verification failed") -> None:
        if not cond:
            raise RuntimeError(msg)

    # 9a. Signed zero (+0 vs -0) in Q_8 and S_16: tree backtrack -> +0, closed square -> -0,
    #     mirror triangles -> +1 vs -1, and CollectiveWork counter-wave decomposition:
    def q8_mul(x: tuple[int, int, int], y: tuple[int, int, int]) -> tuple[int, int, int]:
        s, a, b = x
        t, c, d = y
        return (s ^ t ^ (a & c) ^ (b & d) ^ (b & c), a ^ c, b ^ d)

    def q8_inv(u: tuple[int, int, int]) -> tuple[int, int, int]:
        s, a, b = u
        return (s, 0, 0) if (a == 0 and b == 0) else (s ^ 1, a, b)

    all_q8 = [(s, a, b) for s in (0, 1) for a in (0, 1) for b in (0, 1)]
    zeros_q8 = [g for g in all_q8 if (g[1], g[2]) == (0, 0)]
    require(zeros_q8 == [(0, 0, 0), (1, 0, 0)])
    anti_pairs = [(A, B) for A in all_q8 for B in all_q8 if q8_mul(A, B) != q8_mul(B, A)]
    require(len(anti_pairs) == 24)
    for A, B in anti_pairs:
        require(q8_mul(q8_mul(q8_mul(A, B), q8_inv(B)), q8_inv(A)) == (0, 0, 0))
        require(q8_mul(q8_mul(q8_mul(A, B), B), A) == (0, 0, 0))
        sq = q8_mul(q8_mul(q8_mul(A, B), q8_inv(A)), q8_inv(B))
        require(sq == (1, 0, 0) and q8_mul(q8_mul(q8_mul(A, B), A), B) == (1, 0, 0))
        require(q8_mul(sq, sq) == (0, 0, 0))
        C = q8_mul(A, B)
        require(q8_mul(q8_mul(A, B), q8_inv(C)) == (0, 0, 0))
        require(q8_mul(q8_mul(B, A), q8_inv(C)) == (1, 0, 0))

    def counter_wave_zero_sheet(p_a: int, p_b: int, side: bool) -> tuple[int, int, int] | None:
        if p_a + p_b != 0:
            return None
        obs = p_b if side else p_a
        if obs > 0:
            return (0, 0, 0)
        if obs < 0:
            return (1, 0, 0)
        return None

    require(counter_wave_zero_sheet(0, 0, False) is None and counter_wave_zero_sheet(0, 0, True) is None)
    require(counter_wave_zero_sheet(3, -2, False) is None and counter_wave_zero_sheet(3, -2, True) is None)
    for w in range(1, 5):
        for p in (-4, -1, 1, 3, 7):
            q = -p
            require((p + q) ** 2 == 0)
            require((w + w) * (w * p * p + w * q * q) == w * w * (p + q) ** 2 + (w * p - w * q) ** 2)
            require((w + w) * (w * p * p + w * q * q) == 4 * w * w * p * p)
            pole_a = counter_wave_zero_sheet(p, q, False)
            pole_b = counter_wave_zero_sheet(p, q, True)
            require(pole_a is not None and pole_b is not None)
            if p > 0:
                require(pole_a == (0, 0, 0) and pole_b == (1, 0, 0))
            else:
                require(pole_a == (1, 0, 0) and pole_b == (0, 0, 0))
            require(pole_a != pole_b and q8_mul(pole_a, pole_b) == (1, 0, 0))

    # Execute actual S_16 loop words (treeInv, treeFwd -> +0, sqComm, sqFwd -> -0, sq^2 -> +0, TcInv triangles):
    def rot_left_3(y: int) -> int:
        return ((y >> 1) | ((y & 1) << 2)) & 0b111

    def s16_step(x: int, st: tuple[int, int]) -> tuple[int, int]:
        q, s = st
        return (q ^ x, s ^ ((x & rot_left_3(q)).bit_count() & 1))

    def s16_inv(x: int, st: tuple[int, int]) -> tuple[int, int]:
        st1 = s16_step(x, st)
        return (st1[0], st1[1] ^ 1)

    even3_nz = [0b011, 0b110, 0b101]
    for x3 in even3_nz:
        for y3 in even3_nz:
            if x3 == y3:
                continue
            for q0 in range(8):
                for s0 in (0, 1):
                    st0 = (q0, s0)
                    st2 = s16_step(y3, s16_step(x3, st0))
                    require(s16_inv(x3, s16_inv(y3, st2)) == st0)
                    require(s16_step(x3, s16_step(y3, st2)) == st0)
                    sq1 = s16_inv(y3, s16_inv(x3, st2))
                    require(sq1 == (q0, s0 ^ 1) and s16_step(y3, s16_step(x3, st2)) == (q0, s0 ^ 1))
                    sq2 = s16_inv(y3, s16_inv(x3, s16_step(y3, s16_step(x3, sq1))))
                    require(sq2 == st0)
                    tc_inv = s16_inv(y3, s16_inv(x3, st0))
                    require(s16_step(x3, s16_step(y3, tc_inv)) == st0)
                    require(s16_step(y3, s16_step(x3, tc_inv)) == (q0, s0 ^ 1))

    # 9b. 2^D bit-tape coordinate ceiling (exact max == 8 at D = 3, injective-on-subset check)
    #     and (y - x).(z - y) <= 0 in sqrt(d_H):
    for n_bits in (4, 6):
        all_vecs = list(range(1 << n_bits))
        for coords in itertools.combinations(range(n_bits), 3):
            seen_proj = set()
            subset = []
            for v in all_vecs:
                proj = tuple((v >> c) & 1 for c in coords)
                if proj not in seen_proj:
                    seen_proj.add(proj)
                    subset.append(v)
            # Verify projection is genuinely injective on subset AND hits exact ceiling 8:
            projs = [tuple((v >> c) & 1 for c in coords) for v in subset]
            require(len(set(projs)) == len(subset) and len(subset) == 8)

    # Also test constructive Gaussian pivot coordinate extraction on a non-coordinate-aligned
    # Gram-rank-3 subspace in {0, 1}^16 whose 3 basis rows all start at column 2 (so naive
    # first-nonzero without Gaussian elimination returns [2, 2, 2] and fails) and whose span
    # achieves all 8 distinct {0, 1}^16 states:
    basis_16 = [
        [0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0],
        [0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0],
        [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0],
    ]
    def extract_pivots(rows: list[list[int]], n_cols: int) -> list[int]:
        if not rows:
            return []
        u0, tail = rows[0], rows[1:]
        p0 = next((p for p in range(n_cols) if u0[p] != 0), None)
        if p0 is None:
            return [0] + extract_pivots(tail, n_cols)
        piv = u0[p0]
        elim = [[piv * r[p] - r[p0] * u0[p] for p in range(n_cols)] for r in tail]
        return [p0] + extract_pivots(elim, n_cols)

    pivs = extract_pivots(basis_16, 16)
    require(pivs == [2, 4, 6] and len(set(pivs)) == 3)
    submat_3x3 = [[Fraction(row[p]) for p in pivs] for row in basis_16]
    require(exact_rank(submat_3x3) == 3)
    span_bitvecs = []
    for c0 in (-1, 0, 1):
        for c1 in (-1, 0, 1):
            for c2 in (-1, 0, 1):
                vec = tuple(c0 * basis_16[0][p] + c1 * basis_16[1][p] + c2 * basis_16[2][p] for p in range(16))
                if all(v in (0, 1) for v in vec) and vec not in span_bitvecs:
                    span_bitvecs.append(vec)
    piv_projs = [tuple(vec[p] for p in pivs) for vec in span_bitvecs]
    require(len(span_bitvecs) == 8 and len(set(piv_projs)) == 8)
    for x in range(16):
        for y in range(16):
            for z in range(16):
                dot = sum((((y >> p) & 1) - ((x >> p) & 1)) * (((z >> p) & 1) - ((y >> p) & 1)) for p in range(4))
                require(dot <= 0)
                if x != y and y != z and x != z:
                    dxy, dyz, dxz = (x ^ y).bit_count(), (y ^ z).bit_count(), (x ^ z).bit_count()
                    require(dxz == dxy + dyz + 2 * dot and (dxz - dxy - dyz) ** 2 < 4 * dxy * dyz)

    # 9c. N = 16 two-packet approach funnel (144 -> 144[5/9] -> 128 -> 96 -> 80 -> 48 -> 0[9/9, det5=16])
    #     and d = 1 hinge 2*e_2 across N = 8..16:
    def rot_left(n: int, y: int) -> int:
        return ((y >> 1) | ((y & 1) << (n - 1))) & ((1 << n) - 1)

    def rot_right(n: int, y: int, d: int = 1) -> int:
        for _ in range(d):
            y = ((y << 1) | (y >> (n - 1))) & ((1 << n) - 1)
        return y

    def symp(n: int, u: int, v: int) -> int:
        return (((u & rot_left(n, v)).bit_count() & 1) ^ ((v & rot_left(n, u)).bit_count() & 1))

    def det_int(mat: list[list[int]]) -> int:
        sz = len(mat)
        return mat[0][0] if sz == 1 else sum(((-1) ** c) * mat[0][c] * det_int([r[:c] + r[c + 1 :] for r in mat[1:]]) for c in range(sz))

    p0 = [(1 << 0) | (1 << 2) | (1 << 3) | (1 << 5), (1 << 1) | (1 << 2)]
    p0.append(p0[0] ^ p0[1])
    expected_funnel = {
        7: (144, 9, True),
        6: (144, 5, True),
        5: (128, 5, False),
        4: (96, 5, False),
        3: (80, 5, False),
        2: (48, 5, False),
        1: (0, 9, False),
    }
    for d, (exp_det, exp_comm, exp_disjoint) in expected_funnel.items():
        pd = [rot_right(16, v, d) for v in p0]
        vecs6 = p0 + pd
        g6 = [[(u & v).bit_count() for v in vecs6] for u in vecs6]
        comm = sum(1 for u in p0 for v in pd if symp(16, u, v) == 0)
        disjoint = all((u & v) == 0 for u in p0 for v in pd)
        require(det_int(g6) == exp_det and comm == exp_comm and disjoint == exp_disjoint)

    for n_ring in range(8, 17):
        pd1 = [rot_right(n_ring, v, 1) for v in p0]
        require(all(symp(n_ring, u, v) == 0 for u in p0 for v in pd1))
        for bit in range(n_ring):
            lhs = ((p0[0] >> bit) & 1) + ((p0[1] >> bit) & 1) - ((p0[2] >> bit) & 1)
            rhs = ((pd1[1] >> bit) & 1) + ((pd1[2] >> bit) & 1) - ((pd1[0] >> bit) & 1)
            hinge = 2 if bit == 2 else 0
            require(lhs == hinge and rhs == hinge)
        vecs5 = p0 + pd1[:2]
        g5 = [[(u & v).bit_count() for v in vecs5] for u in vecs5]
        require(det_int(g5) == 16)

    # 9d. Echo ball 3*M(r) = 4r^3 + 6r^2 + 8r + 3 (verified against explicit Z^3 l1 lattice points!),
    #     S(r) = 4r^2 + 2, Delta^3 M = 8, Delta^4 M = 0, CRT Z_{p1*p2*p3} ring bijection,
    #     Heisenberg C^(n^2), and 2-step coincidence counts (12 vs 8 vs 0):
    m_vals = []
    for r in range(8):
        num = 4 * r**3 + 6 * r**2 + 8 * r + 3
        require(num % 3 == 0)
        m_r = num // 3
        m_vals.append(m_r)
        ball_pts = [
            (x, y, z)
            for x in range(-r, r + 1)
            for y in range(-(r - abs(x)), r - abs(x) + 1)
            for z in range(-(r - abs(x) - abs(y)), r - abs(x) - abs(y) + 1)
        ]
        require(len(ball_pts) == len(set(ball_pts)) == m_r)
        if r >= 1:
            require(m_vals[r] - m_vals[r - 1] == 4 * r * r + 2)
    d1 = [m_vals[i + 1] - m_vals[i] for i in range(len(m_vals) - 1)]
    d2 = [d1[i + 1] - d1[i] for i in range(len(d1) - 1)]
    d3 = [d2[i + 1] - d2[i] for i in range(len(d2) - 1)]
    d4 = [d3[i + 1] - d3[i] for i in range(len(d3) - 1)]
    require(all(v == 8 for v in d3) and all(v == 0 for v in d4))

    for p1_c, p2_c, p3_c in ((2, 3, 5), (3, 5, 7)):
        mod_all = p1_c * p2_c * p3_c
        fwd = {t: (t % p1_c, t % p2_c, t % p3_c) for t in range(mod_all)}
        inv = {triple: t for t, triple in fwd.items()}
        require(len(inv) == mod_all)
        for t in range(mod_all):
            require(inv[fwd[t]] == t)
        for t in range(0, mod_all, 7):
            for s in range(0, mod_all, 11):
                rt, rs = fwd[t], fwd[s]
                require(fwd[(t + s) % mod_all] == ((rt[0] + rs[0]) % p1_c, (rt[1] + rs[1]) % p2_c, (rt[2] + rs[2]) % p3_c))
                require(fwd[(t * s) % mod_all] == ((rt[0] * rs[0]) % p1_c, (rt[1] * rs[1]) % p2_c, (rt[2] * rs[2]) % p3_c))

    def h_mul(p: tuple[int, int, int], q: tuple[int, int, int]) -> tuple[int, int, int]:
        return (p[0] + q[0], p[1] + q[1], p[2] + q[2] + p[0] * q[1])

    def h_inv(p: tuple[int, int, int]) -> tuple[int, int, int]:
        return (-p[0], -p[1], -p[2] + p[0] * p[1])

    for n in range(8):
        an, bn = (n, 0, 0), (0, n, 0)
        comm_n = h_mul(h_mul(an, bn), h_mul(h_inv(an), h_inv(bn)))
        require(comm_n == (0, 0, n * n))

    six_steps = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]
    z3_hits: dict[tuple[int, int, int], int] = {}
    heis_hits: dict[tuple[int, int, int], int] = {}
    for g1 in six_steps:
        for g2 in six_steps:
            if (-g1[0], -g1[1], -g1[2]) != g2:
                zt = (g1[0] + g2[0], g1[1] + g2[1], g1[2] + g2[2])
                z3_hits[zt] = z3_hits.get(zt, 0) + 1
            if h_inv(g1) != g2:
                ht = h_mul(g1, g2)
                heis_hits[ht] = heis_hits.get(ht, 0) + 1
    f3_words = {(g1, g2) for g1 in range(6) for g2 in range(6) if (g1 ^ 1) != g2}
    require(sum(1 for k, v in z3_hits.items() if k != (0, 0, 0) and v >= 2) == 12)
    require(sum(1 for k, v in heis_hits.items() if k != (0, 0, 0) and v >= 2) == 8)
    require(len(f3_words) == 30)
    print("[OK] 9. Signed zero (+0/-0), 2^D ceiling, N=16 approach funnel & d=1 hinge, echo shell, CRT & Heisenberg verified.")


def verify_relay_genesis_and_causal_time() -> None:
    import math

    # 10a. Number-free RelayWalk stack stepper, Farey mediant coprimality, structural isomers (5 & 8),
    #      2*d subform-reference compression, and d-step fastTowerStand:
    def enter_form(env: dict[str, int], form, frames: list[list]) -> tuple[int, list[list]]:
        while isinstance(form, tuple):
            frames = [list(form[1:])] + frames
            form = form[0]
        # Store remaining turn chain as unary list of 'turn' tokens (no '+' inside step):
        return (env[form], frames)

    def climb_and_handoff(env: dict[str, int], root, frames: list[list]) -> tuple[int, list[list]]:
        idx = 0
        while idx < len(frames) and len(frames[idx]) == 0:
            idx += 1
        if idx == len(frames):
            return enter_form(env, root, [])
        nxt = frames[idx][0]
        rem = frames[idx][1:]
        return enter_form(env, nxt, [rem] + frames[idx + 1 :])

    def relay_step(env: dict[str, int], root, walk: tuple[int, list[list]]) -> tuple[int, list[list]]:
        cur, stack = walk
        if cur > 1:
            return (cur - 1, stack)
        return climb_and_handoff(env, root, stack)

    def run_period_and_handoffs(env: dict[str, int], root) -> tuple[int, list[int]]:
        home = enter_form(env, root, [])
        w = home
        handoffs: list[int] = []
        steps = 0
        while True:
            prev_outer = len(w[1][-1]) if w[1] else 0
            w = relay_step(env, root, w)
            steps += 1
            if w == home:
                return (steps, handoffs)
            curr_outer = len(w[1][-1]) if w[1] else 0
            if curr_outer < prev_outer:
                handoffs.append(steps)

    env12 = {"A": 1, "B": 2}
    env23 = {"A": 2, "B": 3}
    isomers5 = [
        ("A", "A", "A", "B"),
        ("A", "B", "B"),
        ("B", "A", "B"),
        (("A", "B"), "B"),
        ("B", ("A", "B")),
    ]
    isomers8 = [
        ("A", "B", "B"),
        ("B", "A", "B"),
        (("A", "B"), "B"),
        ("B", ("A", "B")),
    ]
    traces5 = []
    for f in isomers5:
        per, tr = run_period_and_handoffs(env12, f)
        require(per == 5)
        traces5.append(tuple(tr))
    require(traces5 == [(1, 2, 3), (1, 3), (2, 3), (3,), (2,)] and len(set(traces5)) == 5)

    traces8 = []
    for f in isomers8:
        per, tr = run_period_and_handoffs(env23, f)
        require(per == 8)
        traces8.append(tuple(tr))
    require(traces8 == [(2, 5), (3, 5), (5,), (3,)] and len(set(traces8)) == 4)

    for a1 in range(1, 7):
        for b1 in range(0, 7):
            for a2 in range(0, 7):
                for b2 in range(1, 7):
                    if a1 * b2 - b1 * a2 in (-1, 1):
                        require(math.gcd(b1 + b2, a1 + a2) == 1)

    def build_tower(d: int):
        t = "U"
        for _ in range(d):
            t = (t, t)
        return t

    def fast_tower_stand(d: int, k: int) -> tuple[int, list[list]]:
        frames: list[list] = []
        q = k
        for lvl in range(d):
            frames.append([build_tower(lvl)] if (q % 2 == 0) else [])
            q //= 2
        return (1, frames)

    for d in range(6):
        tower = build_tower(d)
        doubling_table: list[list[int]] = [[]] + [[k, k] for k in range(d)]
        total_subform_refs = sum(len(ch) for ch in doubling_table)
        require(len(doubling_table) == d + 1 and total_subform_refs == 2 * d)
        for k_lvl in range(d):
            require(sum(ch.count(k_lvl) for ch in doubling_table) == 2)
        env_u = {"U": 1}
        per_d, _ = run_period_and_handoffs(env_u, tower)
        require(per_d == (1 << d))
        w = enter_form(env_u, tower, [])
        for k in range((1 << d) + 5):
            require(fast_tower_stand(d, k) == w)
            w = relay_step(env_u, tower, w)

    # 10b. Ownership vs cyclic interaction arena & confluent 3-mode releaseCascade:
    shares_dag = {0: [], 1: [], 2: [0, 0], 3: [1, 2], 4: [2], 5: [4]}
    roots = [3]
    # Reachable from root 3: {3} (Active), {1, 2, 0} (Latent), {4, 5} (Reclaimable)
    expected_survive = {0, 1, 2, 3}
    for perm in itertools.permutations([0, 1, 2, 3, 4, 5]):
        live = {i: True for i in range(6)}
        keepers = {
            v: roots.count(v) + sum(shares_dag[u].count(v) for u in range(6) if live[u])
            for v in range(6)
        }
        # Repeat schedule passes until quiescent:
        changed = True
        while changed:
            changed = False
            for u in perm:
                if live[u] and keepers[u] == 0:
                    live[u] = False
                    for ch in shares_dag[u]:
                        keepers[ch] -= 1
                    changed = True
        surv = {i for i, lv in live.items() if lv}
        require(surv == expected_survive)
        for p in surv:
            require(all(ch in surv for ch in shares_dag[p]))

    # 10c. Disjoint two-node handoff commutation, paused budget plateau, rational (p+q, p-q, 4pq),
    #      Pythagorean velocity addition, and generalized Lagrange identity on multi-segment histories:
    def two_node_step(src: int, dst: int, period: int, st: dict[int, tuple[int, int]]) -> dict[int, tuple[int, int]]:
        out = dict(st)
        ph_s, bat_s = st[src]
        ph_d, bat_d = st[dst]
        next_ph = (ph_s + 1) % period if period > 0 else (ph_s + 1)
        if src == dst:
            if bat_s > 0 and ph_s + 1 >= period:
                out[src] = (0, bat_s)
            else:
                out[src] = (next_ph, bat_s)
        elif bat_s > 0 and ph_s + 1 >= period:
            out[src] = (0, bat_s - 1)
            out[dst] = (ph_d, bat_d + 1)
        else:
            out[src] = (next_ph, bat_s)
        return out

    init_net = {0: (2, 1), 1: (0, 0), 2: (1, 2), 3: (0, 1)}
    s_ab = two_node_step(2, 3, 2, two_node_step(0, 1, 3, init_net))
    s_ba = two_node_step(0, 1, 3, two_node_step(2, 3, 2, init_net))
    require(s_ab == s_ba)
    require(two_node_step(0, 0, 1, {0: (0, 1)})[0] == (0, 1))
    require(two_node_step(0, 0, 0, {0: (0, 0)})[0] == (1, 0))

    # Non-strict step witness at k >= 2:
    for k in range(2, 6):
        require(((2 * k - 1 - 0) // k) == 1 and ((2 * k - 1 - 1) // k) == 1)

    def scale_counter(a: int, b: int, s: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        return (s[0] * Fraction(a, b), s[1] * Fraction(b, a))

    base_s = (Fraction(5, 3), Fraction(7, 2))
    inv_base = 4 * base_s[0] * base_s[1]
    for a1 in range(1, 6):
        for b1 in range(1, 6):
            s1 = scale_counter(a1, b1, base_s)
            t1, x1 = s1[0] + s1[1], s1[0] - s1[1]
            require(4 * s1[0] * s1[1] == inv_base and t1 * t1 - x1 * x1 == inv_base)
            require(scale_counter(b1, a1, s1) == base_s)
            v1 = Fraction(a1 * a1 - b1 * b1, a1 * a1 + b1 * b1)
            tau1 = Fraction(2 * a1 * b1, a1 * a1 + b1 * b1)
            require(v1 * v1 + tau1 * tau1 == 1)
            for a2 in range(1, 5):
                for b2 in range(1, 5):
                    require(scale_counter(a2, b2, s1) == scale_counter(a1 * a2, b1 * b2, base_s))
                    v2 = Fraction(a2 * a2 - b2 * b2, a2 * a2 + b2 * b2)
                    A, B = a1 * a2, b1 * b2
                    v12 = Fraction(A * A - B * B, A * A + B * B)
                    require(v12 == (v1 + v2) / (1 + v1 * v2))
    require(Fraction(3 * 3 - 1 * 1, 3 * 3 + 1 * 1) == Fraction(4, 5))
    require(Fraction(2 * 3 * 1, 3 * 3 + 1 * 1) == Fraction(3, 5))

    for segs in ([(1, 1)], [(1, 0), (0, 1)], [(3, 1), (1, 3)], [(1, 3), (3, 1)], [(2, 1), (3, 2), (-1, 4), (5, 1)]):
        P = sum(a * a for a, _ in segs)
        Q = sum(b * b for _, b in segs)
        S = sum(a * b for a, b in segs)
        T, X, tau_p = P + Q, P - Q, 2 * S
        D = 4 * (P * Q - S * S)
        cross_sq = sum(
            (segs[i][0] * segs[j][1] - segs[j][0] * segs[i][1]) ** 2
            for i in range(len(segs))
            for j in range(i + 1, len(segs))
        )
        require(T * T - X * X - tau_p * tau_p == D and D == 4 * cross_sq and D >= 0)

    # 10d. Mixed-sheet CRT involutions (all parities) and partial-return factoring:
    for p in range(3, 14):
        for q in range(3, 14):
            if math.gcd(p, q) != 1:
                continue
            N = p * q
            xs = [x for x in range(N) if x % p == 1 and x % q == q - 1]
            require(len(xs) == 1)
            x = xs[0]
            require((x * x) % N == 1 and x != 1 and x != N - 1)
            g_m = math.gcd(x - 1, N)
            g_p = math.gcd(x + 1, N)
            require(g_m == p * math.gcd(2, q) and g_p == q * math.gcd(2, p))
            require(1 < g_m < N and 1 < g_p < N)
            if p == 3 and q == 4:
                require(x == 7 and g_m == 6 and g_p == 4)
            if p % 2 == 1 and q % 2 == 1:
                require(g_m == p and g_p == q)

    for p, q in ((2, 3), (3, 4), (5, 7), (4, 9)):
        N = p * q
        for x in range(1, 25):
            for y in range(1, 25):
                if x % p == y % p and x % q != y % q:
                    d = math.gcd(abs(x - y), N)
                    require(1 < d < N and d % p == 0 and N % d == 0)

    print("[OK] 10. Relay trees (2d refs, d-step fastTowerStand), ownership DAG/GC, rational (p+q,p-q,4pq) & Lagrange, mixed-sheet CRT verified.")


def verify_collective_transition_and_history_monoid() -> None:
    import itertools

    # 11a. Saturated single-carrier zero-move boundary, Mode 2 1-latch unlock, flow balance & Mode 4 cycles:
    cap = (2, 1)
    loc0 = (0, 0, 1)  # saturated: count(0)=2, count(1)=1
    for loc1 in itertools.product(range(2), repeat=3):
        counts1 = tuple(sum(1 for x in loc1 if x == v) for v in range(2))
        moved = sum(1 for i in range(3) if loc1[i] != loc0[i])
        in_c = tuple(sum(1 for i in range(3) if loc0[i] != v and loc1[i] == v) for v in range(2))
        out_c = tuple(sum(1 for i in range(3) if loc0[i] == v and loc1[i] != v) for v in range(2))
        if all(counts1[v] <= cap[v] for v in range(2)) and moved <= 1:
            require(loc1 == loc0)
        require((counts1 == cap) == all(counts1[v] <= cap[v] for v in range(2)))
        require((counts1 == cap) == (in_c == out_c))

    # Unit capacities cap = (1, 1, 1, 1): every saturated loc1 != loc0 decomposes into simple cycles k >= 2
    loc_unit = (0, 1, 2, 3)
    for loc1 in itertools.product(range(4), repeat=4):
        counts1 = tuple(sum(1 for x in loc1 if x == v) for v in range(4))
        if counts1 == (1, 1, 1, 1) and loc1 != loc_unit:
            require(len(set(loc1)) == 4)
            for i in range(4):
                if loc1[i] != i:
                    orb = [i]
                    cur = loc1[i]
                    while cur != i:
                        require(cur not in orb)
                        orb.append(cur)
                        cur = loc1[cur]
                    require(2 <= len(orb) <= 4)

    # Mode 2 single transient latch unlocks every saturated k-ring in k + 1 single-carrier steps:
    for k in range(2, 8):
        cur = [("berth", i) for i in range(k)]
        for s in range(k + 1):
            nxt = list(cur)
            if s == 0:
                nxt[k - 1] = ("latch",)
            elif s < k:
                mover = k - 1 - s
                nxt[mover] = ("berth", mover + 1)
            else:
                nxt[k - 1] = ("berth", 0)
            require(sum(1 for i in range(k) if nxt[i] != cur[i]) == 1)
            for v in range(k):
                require(sum(1 for x in nxt if x == ("berth", v)) <= 1)
            require(sum(1 for x in nxt if x == ("latch",)) <= 1)
            cur = nxt
        require(cur == [("berth", (i + 1) % k) for i in range(k)])

    # MutualLock cycle disjointness and rotation-invariant leaderless cycleShift:
    def rotate_list(r: int, xs: list[int]) -> list[int]:
        if not xs:
            return []
        m = r % len(xs)
        return xs[m:] + xs[:m]

    def cycle_shift(cyc: list[int], b: int) -> int:
        if len(cyc) >= 2 and b in cyc:
            idx = cyc.index(b)
            return cyc[(idx + 1) % len(cyc)]
        return b

    c1, c2 = [0, 2, 4], [1, 3]
    require(set(c1).isdisjoint(set(c2)))
    for r in range(10):
        c1_rot = rotate_list(r, c1)
        require([cycle_shift(c1_rot, b) for b in range(6)] == [cycle_shift(c1, b) for b in range(6)])

    # 11b. 4-ring neighbor-check counterexample, CommittedEscrow + epoch +1 safety, P_cap=1 vs P_cap>=k:
    # 4-ring A(0)->B(1)->C(2)->D(3)->A(0): D, A, B ready, C unready (stays at 2)
    partial_shift = (1, 2, 2, 0)
    partial_counts = tuple(sum(1 for x in partial_shift if x == v) for v in range(4))
    require(partial_counts[2] == 2 and partial_counts[3] == 0)

    # Confirmed collective shift primitive: berth conservation, rotation invariance, +1 epoch & replay immunity
    for k in range(2, 7):
        nodes = {
            b: {"loc": b, "phase": "CommittedEscrow", "mc": True, "epoch": 5, "succ": (b + 1) % k, "pred": (b - 1) % k}
            for b in range(k)
        }
        nodes[k] = {"loc": k, "phase": "Idle", "mc": False, "epoch": 9, "succ": None, "pred": None}
        cyc = list(range(k))

        def confirmed(st: dict[int, dict[str, object]], ring: list[int]) -> bool:
            if len(ring) < 2 or len(set(ring)) != len(ring):
                return False
            ep0 = st[ring[0]]["epoch"]
            for idx, cur_b in enumerate(ring):
                nxt_b = ring[(idx + 1) % len(ring)]
                nc, nn = st[cur_b], st[nxt_b]
                if not (
                    nc["phase"] == "CommittedEscrow"
                    and nc["mc"] is True
                    and nc["succ"] == nxt_b
                    and nn["pred"] == cur_b
                    and nc["epoch"] == ep0
                    and nn["epoch"] == ep0
                    and nc["loc"] != nn["loc"]
                ):
                    return False
            return True

        def apply_shift(st: dict[int, dict[str, object]], ring: list[int]) -> dict[int, dict[str, object]]:
            if not confirmed(st, ring):
                return {b: dict(v) for b, v in st.items()}
            out: dict[int, dict[str, object]] = {}
            for b, v in st.items():
                if b in ring:
                    nb = cycle_shift(ring, b)
                    out[b] = {
                        "loc": st[nb]["loc"],
                        "phase": "Idle",
                        "mc": False,
                        "epoch": int(v["epoch"]) + 1,
                        "succ": None,
                        "pred": None,
                    }
                else:
                    out[b] = dict(v)
            return out

        st_after = apply_shift(nodes, cyc)
        for r in range(k + 2):
            require(confirmed(nodes, rotate_list(r, cyc)) is True)
            require(apply_shift(nodes, rotate_list(r, cyc)) == st_after)
            require(confirmed(st_after, rotate_list(r, cyc)) is False)
            require(apply_shift(st_after, rotate_list(r, cyc)) == st_after)
        for v in range(k + 1):
            c_before = sum(1 for b in nodes if nodes[b]["loc"] == v)
            c_after = sum(1 for b in st_after if st_after[b]["loc"] == v)
            require(c_before == c_after == 1)
        for b in cyc:
            require(st_after[b]["epoch"] == 6 and st_after[b]["loc"] == (b + 1) % k)
        require(st_after[k]["epoch"] == 9 and st_after[k]["loc"] == k)

    # Probe mailbox P_cap = 1 deadlock vs P_cap >= k k-round traversal (k^2 hops, 0 drops):
    def run_probe_ring(k: int, p_cap: int, rounds: int) -> tuple[int, int, list[bool], int]:
        ep = [10 + u for u in range(k)]
        buf: list[list[list[object]]] = [[[u, ep[u], True]] for u in range(k)]
        returned = [False] * k
        hops = 0
        drops = 0
        for _ in range(rounds):
            for u in range(k):
                idx = next((i for i, c in enumerate(buf[u]) if c[2] is True), None)
                if idx is None:
                    continue
                orig, c_ep, _ = buf[u][idx]
                v = (u + 1) % k
                if v == orig and ep[v] == c_ep:
                    buf[u][idx][2] = False
                    returned[v] = True
                    hops += 1
                elif any(c[0] == orig and c[1] == c_ep for c in buf[v]):
                    buf[u][idx][2] = False
                    hops += 1
                elif len(buf[v]) < p_cap:
                    buf[u][idx][2] = False
                    buf[v].append([orig, c_ep, True])
                    hops += 1
                else:
                    drops += 1
        max_len = max(len(b) for b in buf)
        return hops, drops, returned, max_len

    for k in range(2, 7):
        h1, d1, ret1, m1 = run_probe_ring(k, 1, k + 2)
        require(h1 == 0 and d1 == k * (k + 2) and not any(ret1) and m1 == 1)
        for p_cap in (k, k + 3):
            hk, dk, retk, mk = run_probe_ring(k, p_cap, k)
            require(hk == k * k and dk == 0 and all(retk) and mk == k <= p_cap)

    # 11c. Non-commutative causal history monoid <P, Q, S, J> and composite-fusion contrast for D:
    def h_then(h1: tuple[int, int, int, int], h2: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
        p1, q1, s1, j1 = h1
        p2, q2, s2, j2 = h2
        return (p1 + p2, q1 + q2, s1 + s2, j1 + j2 + p1 * q2 - q1 * p2)

    def h_fold(steps: list[tuple[int, int, int]]) -> tuple[int, int, int, int]:
        acc = (0, 0, 0, 0)
        for p, q, s in steps:
            acc = h_then(acc, (p, q, s, 0))
        return acc

    def h_disc_d(h: tuple[int, int, int, int]) -> int:
        p, q, s, _ = h
        return 4 * (p * q - s * s)

    sample_histories = [
        [(9, 1, 3), (1, 9, 3)],
        [(1, 9, 3), (9, 1, 3)],
        [(9, 1, 3), (1, 9, 3), (9, 1, 3)],
        [(1, 0, 0), (1, 0, 0), (0, 1, 0), (0, 1, 0), (1, 0, 0)],
        [(2, 5, 3), (7, 1, 2), (4, 9, 6), (3, 3, 3)],
    ]
    for xs in sample_histories:
        summary = h_fold(xs)
        require(h_then((0, 0, 0, 0), summary) == summary and h_then(summary, (0, 0, 0, 0)) == summary)
        pair_j = sum(
            xs[i][0] * xs[j][1] - xs[i][1] * xs[j][0]
            for i in range(len(xs))
            for j in range(i + 1, len(xs))
        )
        require(summary[3] == pair_j)
        rev_summary = h_fold(list(reversed(xs)))
        require(rev_summary == (summary[0], summary[1], summary[2], -summary[3]))
        if xs == list(reversed(xs)):
            require(summary[3] == 0)
        # Associativity across all 3-way splits:
        for i in range(len(xs) + 1):
            for j in range(i, len(xs) + 1):
                a, b, c = h_fold(xs[:i]), h_fold(xs[i:j]), h_fold(xs[j:])
                require(h_then(h_then(a, b), c) == h_then(a, h_then(b, c)))
                require(h_then(a, b)[3] - h_then(b, a)[3] == 2 * (a[0] * b[1] - a[1] * b[0]))

    # Explicit calibration contrasts:
    h_fwd = h_fold([(9, 1, 3), (1, 9, 3)])
    h_rev = h_fold([(1, 9, 3), (9, 1, 3)])
    require(h_fwd == (10, 10, 6, 80) and h_rev == (10, 10, 6, -80))
    require(h_disc_d(h_fwd) == 256 and h_disc_d(h_rev) == 256)

    A, B = (1, 0, 0), (0, 1, 0)
    require(h_fold([A, A, B])[3] == 2 and h_fold([A, B, A])[3] == 0 and h_fold([B, A, A])[3] == -2)
    h_pal_comp = h_fold([(9, 1, 3), (1, 9, 3), (9, 1, 3)])
    require(h_pal_comp[3] == 0 and h_disc_d(h_pal_comp) == 512 > 0)

    w_aabba = [A, A, B, B, A]
    w_abaab = [A, B, A, A, B]
    require(w_aabba != w_abaab and h_fold(w_aabba) == h_fold(w_abaab) == (3, 2, 0, 2))

    # Unbound primary steps vs m-fold born bilateral composite:
    for t_a in range(1, 7):
        for t_b in range(1, 7):
            h_unbound = h_fold([(t_a, 0, 0), (0, t_b, 0)])
            require(h_unbound == (t_a, t_b, 0, t_a * t_b) and h_disc_d(h_unbound) == 4 * t_a * t_b > 0)
    for a in range(1, 6):
        for b in range(1, 6):
            comp = (a * a, b * b, a * b)
            for m in range(0, 8):
                hm = h_fold([comp] * m)
                require(hm == (m * a * a, m * b * b, m * a * b, 0) and h_disc_d(hm) == 0)

    # 11d. Exact memory break-even threshold E(n) = n * (w0 - w1) - C:
    for w0 in range(1, 13):
        for w1 in range(0, w0):
            for c_cost in range(0, 41):
                n_star = c_cost // (w0 - w1) + 1
                for n in range(0, 46):
                    e_n = n * (w0 - w1) - c_cost
                    e_next = (n + 1) * (w0 - w1) - c_cost
                    require(e_n < e_next)
                    require((e_n > 0) == (n >= n_star))
                e_star = n_star * (w0 - w1) - c_cost
                require(1 <= e_star <= w0 - w1)

    print("[OK] 11. Collective transitions (Modes 1/2/4/5, Escrow/epoch, P_cap), <P,Q,S,J> monoid & memory break-even verified.")


def verify_saved_agreement_and_fixed_capacity() -> None:
    import itertools

    def rotate_list(r: int, xs: list[int]) -> list[int]:
        if not xs:
            return []
        m = r % len(xs)
        return xs[m:] + xs[:m]

    def cycle_shift(cyc: list[int], b: int) -> int:
        if len(cyc) >= 2 and b in cyc:
            idx = cyc.index(b)
            return cyc[(idx + 1) % len(cyc)]
        return b

    # 12a. Individual participant epochs vs uniform epoch on collective rings:
    hetero_nodes = {
        0: {"loc": 0, "phase": "CommittedEscrow", "mc": True, "epoch": 3, "target": 1, "succ": (1, 0), "pred": (2, 11)},
        1: {"loc": 1, "phase": "CommittedEscrow", "mc": True, "epoch": 0, "target": 2, "succ": (2, 11), "pred": (0, 3)},
        2: {"loc": 2, "phase": "CommittedEscrow", "mc": True, "epoch": 11, "target": 0, "succ": (0, 3), "pred": (1, 0)},
        3: {"loc": 2, "phase": "Idle", "mc": False, "epoch": 42, "target": None, "succ": None, "pred": None},
    }

    def indiv_confirmed(st: dict[int, dict[str, object]], ring: list[int]) -> bool:
        if len(ring) < 2 or len(set(ring)) != len(ring):
            return False
        for idx, cur_b in enumerate(ring):
            nxt_b = ring[(idx + 1) % len(ring)]
            nc, nn = st[cur_b], st[nxt_b]
            if not (
                nc["phase"] == "CommittedEscrow"
                and nc["mc"] is True
                and nc["succ"] == (nxt_b, nn["epoch"])
                and nn["pred"] == (cur_b, nc["epoch"])
                and nc["target"] == nn["loc"]
                and nc["loc"] != nn["loc"]
            ):
                return False
        return True

    def uniform_confirmed(st: dict[int, dict[str, object]], ring: list[int]) -> bool:
        if not indiv_confirmed(st, ring):
            return False
        ep0 = st[ring[0]]["epoch"]
        return all(st[b]["epoch"] == ep0 for b in ring)

    def apply_indiv_shift(st: dict[int, dict[str, object]], ring: list[int]) -> dict[int, dict[str, object]]:
        if not indiv_confirmed(st, ring):
            return {b: dict(v) for b, v in st.items()}
        out: dict[int, dict[str, object]] = {}
        for b, v in st.items():
            if b in ring:
                nb = cycle_shift(ring, b)
                out[b] = {
                    "loc": st[nb]["loc"],
                    "phase": "Idle",
                    "mc": False,
                    "epoch": int(v["epoch"]) + 1,
                    "target": None,
                    "succ": None,
                    "pred": None,
                }
            else:
                out[b] = dict(v)
        return out

    ring3 = [0, 1, 2]
    require(indiv_confirmed(hetero_nodes, ring3) is True)
    require(uniform_confirmed(hetero_nodes, ring3) is False)
    after_hetero = apply_indiv_shift(hetero_nodes, ring3)
    require([after_hetero[b]["epoch"] for b in range(4)] == [4, 1, 12, 42])
    require([after_hetero[b]["loc"] for b in range(4)] == [1, 2, 0, 2])
    for r in range(6):
        rot = rotate_list(r, ring3)
        require(indiv_confirmed(hetero_nodes, rot) is True)
        require(apply_indiv_shift(hetero_nodes, rot) == after_hetero)
        require(indiv_confirmed(after_hetero, rot) is False)
    for v in range(3):
        require(sum(1 for b in hetero_nodes if hetero_nodes[b]["loc"] == v) ==
                sum(1 for b in after_hetero if after_hetero[b]["loc"] == v))

    # 12b. Four-attribute unique physical berth pool (u, primaryHome, orgOwner, resident):
    c_init = 5
    primary_home = [0, 0, 1, 1, 2]  # P = 3 (A, B, C)
    org_init = [0, 0, 1, 1, 2]      # V = 5 (0..2 primary, 3=<A,B>, 4=<<A,B>,C>)
    resident_full = [0, 1, 2, 3, 4] # K = 5 saturated

    def phys_cap(org: list[int], v_count: int) -> list[int]:
        return [sum(1 for x in org if x == v) for v in range(v_count)]

    require(sum(phys_cap(org_init, 5)) == c_init)
    # Birth v=3 from berths {1, 2}, then nested v=4 from berths {1, 4}:
    org_b1 = [3 if u in (1, 2) else org_init[u] for u in range(c_init)]
    org_b2 = [4 if u in (1, 4) else org_b1[u] for u in range(c_init)]
    require(sum(phys_cap(org_b1, 5)) == c_init and sum(phys_cap(org_b2, 5)) == c_init)
    require(phys_cap(org_b1, 5)[3] == 2)
    # Dissolve single composite v=3 from org_b1:
    org_diss1 = [org_init[u] if org_b1[u] == 3 else org_b1[u] for u in range(c_init)]
    require(org_diss1 == org_init)
    # Cascade dissolve {3, 4} from org_b2:
    org_casc = [org_init[u] if org_b2[u] in (3, 4) else org_b2[u] for u in range(c_init)]
    require(org_casc == org_init)
    # Intrinsic stack-backed push/pop reversibility (distinguishing (A,B) vs (B,A) merges without external priorOwner):
    for init_ab in ([0, 1], [1, 0]):
        st_org = list(init_ab)
        st_stack: list[list[int]] = [[], []]
        # Push merge of both berths into composite 2:
        for u in range(2):
            st_stack[u].insert(0, st_org[u])
            st_org[u] = 2
        require(st_org == [2, 2])
        # Pop dissolve composite 2 from state alone:
        for u in range(2):
            if st_org[u] == 2:
                st_org[u] = st_stack[u].pop(0)
        require(st_org == init_ab and st_stack == [[], []])
    # Primary visibility unchanged across all nested births:
    require([sum(1 for x in primary_home if x == p) for p in range(3)] == [2, 2, 1])

    # Unilateral birth impossibility under full saturation (requires >= 2 participating carriers):
    for k0 in range(c_init):
        # Try all org' in {0,1,2,3}^5 trying to delegate >=1 from share 0 and >=1 from share 1 to vComp=3
        for org_prime in itertools.product(range(4), repeat=c_init):
            non_evicting = all(
                org_prime[u] == org_init[u]
                for u in range(c_init)
                if resident_full[u] != k0
            )
            del_s0 = sum(1 for u in range(c_init) if org_init[u] == 0 and org_prime[u] == 3)
            del_s1 = sum(1 for u in range(c_init) if org_init[u] == 1 and org_prime[u] == 3)
            require(not (non_evicting and del_s0 >= 1 and del_s1 >= 1))

    # Zero single-carrier movement on fully occupied fixed-capacity pool even with composite v=3:
    vessel_loc0 = tuple(org_b1[u] for u in range(4))
    cap_b1 = phys_cap([org_b1[u] for u in range(4)], 4)
    for vloc1 in itertools.product(range(4), repeat=4):
        moved = sum(1 for i in range(4) if vloc1[i] != vessel_loc0[i])
        fits = all(sum(1 for x in vloc1 if x == v) <= cap_b1[v] for v in range(4))
        if fits and moved <= 1:
            require(vloc1 == vessel_loc0)

    # 12c. Saved agreement continuation, primary contact vs essential perturbation, causal locality:
    # 6 physical berths split into two disjoint saved contours [0, 1, 2] and [3, 4], plus idle [5]
    def make_saved_world() -> list[dict[str, object]]:
        w = []
        for u in range(6):
            if u in (0, 1, 2):
                nxt = (u + 1) % 3
                own = 3
                ph = 7
                rdy = True
            elif u in (3, 4):
                nxt = 4 if u == 3 else 3
                own = 4
                ph = 2
                rdy = True
            else:
                nxt = None
                own = 2
                ph = 0
                rdy = False
            w.append({
                "prim": u % 3,
                "owner": own,
                "exp_owner": own,
                "res": u,
                "exp_res": u,
                "target": nxt,
                "ready": rdy,
                "phase": ph,
                "note": 0,
            })
        return w

    def intact(w: list[dict[str, object]], c: list[int]) -> bool:
        if len(c) < 2 or len(set(c)) != len(c):
            return False
        ph0 = w[c[0]]["phase"]
        for i, cur_u in enumerate(c):
            nxt_u = c[(i + 1) % len(c)]
            bc, bn = w[cur_u], w[nxt_u]
            if not (
                bc["res"] is not None
                and bc["exp_res"] == bc["res"]
                and bc["exp_owner"] == bc["owner"]
                and bc["ready"] is True
                and bc["phase"] == ph0
                and bn["phase"] == ph0
                and bc["target"] == nxt_u
                and cur_u != nxt_u
            ):
                return False
        return True

    def step_contour(w: list[dict[str, object]], c: list[int]) -> list[dict[str, object]]:
        if not intact(w, c):
            return [dict(b) for b in w]
        rev = list(reversed(c))
        out = [dict(b) for b in w]
        for u in c:
            pred_u = cycle_shift(rev, u)
            out[u]["res"] = w[pred_u]["res"]
            out[u]["exp_res"] = w[pred_u]["exp_res"]
            out[u]["phase"] = int(w[u]["phase"]) + 1
        return out

    w0_s = make_saved_world()
    c_a, c_b = [0, 1, 2], [3, 4]
    require(intact(w0_s, c_a) and intact(w0_s, c_b))
    # Advance c_a 3 steps -> exact periodic return of residents while preserving intact at every step:
    cur_w = [dict(b) for b in w0_s]
    for step_idx in range(1, 7):
        cur_w = step_contour(cur_w, c_a)
        require(intact(cur_w, c_a) and intact(cur_w, c_b))
        require(sorted(b["res"] for b in cur_w) == list(range(6)))
        if step_idx % 3 == 0:
            require([b["res"] for b in cur_w] == [b["res"] for b in w0_s])

    # Non-essential primary contact on prim == 1 updates note while keeping both contours intact:
    w_note = [dict(b) for b in w0_s]
    for b in w_note:
        if b["prim"] == 1:
            b["note"] = 99
    require(w_note[1]["note"] == 99 and w_note[4]["note"] == 99)
    require(intact(w_note, c_a) and intact(w_note, c_b))

    # Single-berth essential perturbation on u=1 (including BOTH res=None AND carrier swap res=5!) breaks ONLY c_a:
    for field, bad_val in (("target", 0), ("ready", False), ("owner", 0), ("res", None), ("res", 5), ("phase", 8)):
        w_bad = [dict(b) for b in w0_s]
        w_bad[1][field] = bad_val
        require(not intact(w_bad, c_a) and step_contour(w_bad, c_a) == w_bad)
        require(intact(w_bad, c_b))
        broken = sum(1 for c in (c_a, c_b) if not intact(w_bad, c))
        require(broken == 1)

    # 12d. Non-tautological positive-budget efficiency effLt(N1, W1, N2, W2) vs E(N2) = N2 * (w0 - w1) - C:
    def eff_lt(n1: int, w1_tot: int, n2: int, w2_tot: int) -> bool:
        return w1_tot > 0 and w2_tot > 0 and n1 * w2_tot < n2 * w1_tot

    require(not eff_lt(1, 1, 1, 0) and not eff_lt(1, 0, 1, 1))
    for w0 in range(1, 9):
        for w1 in range(0, 9):
            for c_cost in range(0, 18):
                for n1 in range(1, 5):
                    for n2 in range(0, 16):
                        w1_tot = n1 * w0
                        w2_tot = c_cost + n2 * w1
                        lhs = eff_lt(n1, w1_tot, n2, w2_tot)
                        e2 = n2 * (w0 - w1) - c_cost
                        require(lhs == (w2_tot > 0 and e2 > 0))
                        if w0 <= w1:
                            require(e2 <= 0 and not lhs)
                        elif c_cost > 0 or w1 > 0:
                            n_star = c_cost // (w0 - w1) + 1
                            require(lhs == (n2 >= n_star))

    print("[OK] 12. GENESIS III.5 individual epochs, 4-attr C_init pool, saved-agreement locality & conditional eta verified.")


def main() -> None:
    verify_spinor_teleport()
    verify_three_state_spins()
    verify_hanoi_and_sierpinski()
    verify_hypercube_geometry()
    verify_bitwise_q8_and_clifford_groups()
    verify_chiral_split_and_nilpotent_recovery()
    verify_car_hurwitz_and_counterexample_u()
    verify_cyclic_phase_and_ring_packet()
    verify_relational_space_and_signed_zero()
    verify_relay_genesis_and_causal_time()
    verify_collective_transition_and_history_monoid()
    verify_saved_agreement_and_fixed_capacity()
    print("\nALL 12 EXACT VERIFICATION SUITES PASSED.")


if __name__ == "__main__":
    main()
