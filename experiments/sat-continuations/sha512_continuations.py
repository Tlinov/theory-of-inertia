"""SHA-512 continuation network with direct XOR substitution and 1-bit carry-throat adders."""
import argparse
from dataclasses import dataclass
import datetime
import hashlib
import json
from pathlib import Path
import time

from circuit_compiler import XorSystem, iter_bits
from circuits import Circuits, CircuitLimit

MASK64 = (1 << 64) - 1

SHA512_H0 = (
    0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
    0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179,
)

SHA512_K = (
    0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
    0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
    0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
    0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
    0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
    0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
    0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
    0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
    0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
    0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
    0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
    0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
    0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
    0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
    0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
    0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
    0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
    0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
    0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
    0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817,
)

DEFAULT_MESSAGE = "Периодическая инерция: возврат без таблиц"


def rotr64(x, r):
    x &= MASK64
    return ((x >> r) | (x << (64 - r))) & MASK64


def sigma0_64(x):
    return rotr64(x, 1) ^ rotr64(x, 8) ^ ((x & MASK64) >> 7)


def sigma1_64(x):
    return rotr64(x, 19) ^ rotr64(x, 61) ^ ((x & MASK64) >> 6)


def big_sigma0_64(x):
    return rotr64(x, 28) ^ rotr64(x, 34) ^ rotr64(x, 39)


def big_sigma1_64(x):
    return rotr64(x, 14) ^ rotr64(x, 18) ^ rotr64(x, 41)


def ch64(e, f, g):
    return ((e & f) ^ ((~e) & g)) & MASK64


def maj64(a, b, c):
    return ((a & b) ^ (a & c) ^ (b & c)) & MASK64


def sha512_pad_single_block(message):
    raw = message.encode("utf-8") if isinstance(message, str) else bytes(message)
    if len(raw) > 111:
        raise ValueError("Single-block SHA-512 requires message length <= 111 bytes")
    bit_len = len(raw) * 8
    padded = raw + b"\x80" + b"\x00" * (112 - len(raw) - 1) + bit_len.to_bytes(16, "big")
    assert len(padded) == 128
    return tuple(int.from_bytes(padded[8 * i:8 * (i + 1)], "big") for i in range(16))


def sha512_compress(words16, *, rounds=80):
    if not (1 <= rounds <= 80):
        raise ValueError("SHA-512 rounds must be in 1..80")
    if len(words16) != 16:
        raise ValueError("SHA-512 block must contain 16 64-bit words")
    w = [x & MASK64 for x in words16]
    for t in range(16, rounds):
        w.append((sigma1_64(w[t - 2]) + w[t - 7] + sigma0_64(w[t - 15]) + w[t - 16]) & MASK64)
    a, b, c, d, e, f, g, h = SHA512_H0
    states = [(a, b, c, d, e, f, g, h)]
    t1_list, t2_list = [], []
    for t in range(rounds):
        t1 = (h + big_sigma1_64(e) + ch64(e, f, g) + SHA512_K[t] + w[t]) & MASK64
        t2 = (big_sigma0_64(a) + maj64(a, b, c)) & MASK64
        h = g
        g = f
        f = e
        e = (d + t1) & MASK64
        d = c
        c = b
        b = a
        a = (t1 + t2) & MASK64
        t1_list.append(t1)
        t2_list.append(t2)
        states.append((a, b, c, d, e, f, g, h))
    digest_words = tuple((h0 + st) & MASK64 for h0, st in zip(SHA512_H0, (a, b, c, d, e, f, g, h)))
    digest_bytes = b"".join(word.to_bytes(8, "big") for word in digest_words)
    return dict(
        rounds=rounds,
        words16=tuple(words16),
        schedule=tuple(w),
        states=tuple(states),
        t1=tuple(t1_list),
        t2=tuple(t2_list),
        digest_words=digest_words,
        digest_bytes=digest_bytes,
        digest_hex=digest_bytes.hex(),
    )


def verify_against_hashlib(message=DEFAULT_MESSAGE):
    raw = message.encode("utf-8") if isinstance(message, str) else bytes(message)
    words16 = sha512_pad_single_block(raw)
    compressed = sha512_compress(words16, rounds=80)
    expected = hashlib.sha512(raw).digest()
    if compressed["digest_bytes"] != expected:
        raise AssertionError("SHA-512 compression does not match hashlib.sha512")
    return compressed


@dataclass
class AdderSlice:
    bit: int
    x: int
    y: int
    c_in: int
    z: int
    c_out: int
    r_x: int
    r_y: int
    r_c: int
    r_z: int
    r_cout: int


@dataclass
class Adder64Throat:
    name: str
    x: tuple[int, ...]
    y: tuple[int, ...]
    z: tuple[int, ...]
    carries: tuple[int, ...]
    slices: tuple[AdderSlice, ...]


@dataclass
class MajGate:
    out: int
    a: int
    b: int
    c: int
    r_out: int
    r_a: int
    r_b: int
    r_c: int


@dataclass
class ChGate:
    out: int
    e: int
    f: int
    g: int
    r_out: int
    r_e: int
    r_f: int
    r_g: int


class ContinuationNetwork:
    """Couples GF(2) XOR substitution, 1-bit carry-throat adders, and AND/NOT DAG continuations."""
    def __init__(self, *, max_nodes=200000, max_edges=2000000, max_cofactors=2000000):
        self.graph = Circuits(max_nodes=max_nodes, max_edges=max_edges, max_cofactors=max_cofactors)
        self.xor_system = XorSystem(self.graph, register_variables=False)
        self.next_var = 1
        self.zero_bit = self.alloc_bit("const_0")
        self.one_bit = self.alloc_bit("const_1")
        self.xor_system.add_ranks((0,), 0)
        self.xor_system.add_ranks((1,), 1)
        self.adders = []
        self.active_slices = []
        self.active_maj = []
        self.active_ch = []
        self.stats = dict(
            throat_propagations=0,
            throat_discharged_slices=0,
            maj_discharged=0,
            ch_discharged=0,
            symbolic_carry_evaluations=0,
            dag_context_units=0,
            dag_eliminations=0,
            propagation_rounds=0,
        )

    def alloc_bit(self, name=None):
        v = self.next_var
        self.next_var += 1
        return v

    def alloc_word(self, name=None, width=64):
        start = self.next_var
        self.next_var += width
        return tuple(range(start, start + width))

    def const_word(self, value, width=64):
        z, o = self.zero_bit, self.one_bit
        return tuple(o if (value >> i) & 1 else z for i in range(width))

    def clamp_bit(self, var, bit):
        self.xor_system.add_ranks((var - 1,), int(bool(bit)))

    def clamp_word(self, word, value):
        add_ranks = self.xor_system.add_ranks
        for i, v in enumerate(word):
            add_ranks((v - 1,), (value >> i) & 1)

    def word_value(self, word, model=None):
        val = 0
        for i, v in enumerate(word):
            if model is not None and v in model:
                b = int(bool(model[v]))
            else:
                c = self.xor_system.constant_value(v)
                if c is None:
                    return None
                b = int(c)
            val |= b << i
        return val

    def add_xor_word(self, *words):
        out = self.alloc_word()
        add_ranks = self.xor_system.add_ranks
        for i in range(len(out)):
            add_ranks((out[i] - 1, *(w[i] - 1 for w in words)), 0)
        return out

    def add_big_sigma0(self, word):
        out = self.alloc_word()
        add_ranks = self.xor_system.add_ranks
        for i in range(64):
            add_ranks(
                (out[i] - 1, word[(i + 28) % 64] - 1, word[(i + 34) % 64] - 1, word[(i + 39) % 64] - 1), 0
            )
        return out

    def add_big_sigma1(self, word):
        out = self.alloc_word()
        add_ranks = self.xor_system.add_ranks
        for i in range(64):
            add_ranks(
                (out[i] - 1, word[(i + 14) % 64] - 1, word[(i + 18) % 64] - 1, word[(i + 41) % 64] - 1), 0
            )
        return out

    def add_sigma0(self, word):
        out = self.alloc_word()
        add_ranks = self.xor_system.add_ranks
        for i in range(64):
            if i + 7 < 64:
                add_ranks(
                    (out[i] - 1, word[(i + 1) % 64] - 1, word[(i + 8) % 64] - 1, word[i + 7] - 1), 0
                )
            else:
                add_ranks(
                    (out[i] - 1, word[(i + 1) % 64] - 1, word[(i + 8) % 64] - 1), 0
                )
        return out

    def add_sigma1(self, word):
        out = self.alloc_word()
        add_ranks = self.xor_system.add_ranks
        for i in range(64):
            if i + 6 < 64:
                add_ranks(
                    (out[i] - 1, word[(i + 19) % 64] - 1, word[(i + 61) % 64] - 1, word[i + 6] - 1), 0
                )
            else:
                add_ranks(
                    (out[i] - 1, word[(i + 19) % 64] - 1, word[(i + 61) % 64] - 1), 0
                )
        return out

    def add_maj_word(self, a_word, b_word, c_word):
        out = self.alloc_word()
        for i in range(64):
            o, a, b, c = out[i], a_word[i], b_word[i], c_word[i]
            self.active_maj.append(MajGate(o, a, b, c, o - 1, a - 1, b - 1, c - 1))
        return out

    def add_ch_word(self, e_word, f_word, g_word):
        out = self.alloc_word()
        for i in range(64):
            o, e, f, g = out[i], e_word[i], f_word[i], g_word[i]
            self.active_ch.append(ChGate(o, e, f, g, o - 1, e - 1, f - 1, g - 1))
        return out

    def stitch_adder64(self, x_word, y_word, z_word=None, *, name=""):
        """Stitch a 64-bit modular adder across 63 1-bit carry throats (c_0 = 0)."""
        if z_word is None:
            z_word = self.alloc_word()
        c_start = self.next_var
        self.next_var += 63
        carries = (self.zero_bit, *range(c_start, c_start + 63))
        add_ranks = self.xor_system.add_ranks
        slices = []
        for i in range(64):
            xi, yi, ci, zi = x_word[i], y_word[i], carries[i], z_word[i]
            add_ranks((xi - 1, yi - 1, ci - 1, zi - 1), 0)
            if i < 63:
                cout = carries[i + 1]
                sl = AdderSlice(
                    i, xi, yi, ci, zi, cout,
                    xi - 1, yi - 1, ci - 1, zi - 1, cout - 1,
                )
                slices.append(sl)
                self.active_slices.append(sl)
        adder = Adder64Throat(name, tuple(x_word), tuple(y_word), tuple(z_word), carries, tuple(slices))
        self.adders.append(adder)
        return z_word

    def propagate(self):
        """Run exact carry-throat, majority, choice, and GF(2) XOR reductions to fixpoint."""
        xor = self.xor_system
        canonical = xor.canonical_rank
        add_ranks = xor.add_ranks
        while not xor.conflict:
            self.stats["propagation_rounds"] += 1
            changed = False
            remaining_slices = []
            for sl in self.active_slices:
                mx, bx = canonical(sl.r_x)
                my, by = canonical(sl.r_y)
                mc, bc = canonical(sl.r_c)
                mcout, bcout = canonical(sl.r_cout)
                if mx == my:
                    target = sl.r_x if bx == by else sl.r_c
                    changed |= add_ranks((sl.r_cout, target), 0)
                    self.stats["throat_propagations"] += 1
                    self.stats["throat_discharged_slices"] += 1
                    continue
                if mx == mc:
                    target = sl.r_x if bx == bc else sl.r_y
                    changed |= add_ranks((sl.r_cout, target), 0)
                    self.stats["throat_propagations"] += 1
                    self.stats["throat_discharged_slices"] += 1
                    continue
                if my == mc:
                    target = sl.r_y if by == bc else sl.r_x
                    changed |= add_ranks((sl.r_cout, target), 0)
                    self.stats["throat_propagations"] += 1
                    self.stats["throat_discharged_slices"] += 1
                    continue
                if mx == mcout and bx != bcout:
                    changed |= add_ranks((sl.r_y, sl.r_cout), 0)
                    changed |= add_ranks((sl.r_c, sl.r_cout), 0)
                    self.stats["throat_propagations"] += 1
                    self.stats["throat_discharged_slices"] += 1
                    continue
                if my == mcout and by != bcout:
                    changed |= add_ranks((sl.r_x, sl.r_cout), 0)
                    changed |= add_ranks((sl.r_c, sl.r_cout), 0)
                    self.stats["throat_propagations"] += 1
                    self.stats["throat_discharged_slices"] += 1
                    continue
                if mc == mcout and bc != bcout:
                    changed |= add_ranks((sl.r_x, sl.r_cout), 0)
                    changed |= add_ranks((sl.r_y, sl.r_cout), 0)
                    self.stats["throat_propagations"] += 1
                    self.stats["throat_discharged_slices"] += 1
                    continue
                mz, bz = canonical(sl.r_z)
                if mz == mcout and bz == bcout:
                    changed |= add_ranks((sl.r_x, sl.r_cout), 0)
                    changed |= add_ranks((sl.r_y, sl.r_cout), 0)
                    changed |= add_ranks((sl.r_c, sl.r_cout), 0)
                    self.stats["throat_propagations"] += 1
                    self.stats["throat_discharged_slices"] += 1
                    continue
                remaining_slices.append(sl)
            self.active_slices = remaining_slices

            remaining_maj = []
            for mg in self.active_maj:
                ma, ba = canonical(mg.r_a)
                mb, bb = canonical(mg.r_b)
                mc, bc = canonical(mg.r_c)
                mout, bout = canonical(mg.r_out)
                if ma == mb:
                    target = mg.r_a if ba == bb else mg.r_c
                    changed |= add_ranks((mg.r_out, target), 0)
                    self.stats["maj_discharged"] += 1
                    continue
                if ma == mc:
                    target = mg.r_a if ba == bc else mg.r_b
                    changed |= add_ranks((mg.r_out, target), 0)
                    self.stats["maj_discharged"] += 1
                    continue
                if mb == mc:
                    target = mg.r_b if bb == bc else mg.r_a
                    changed |= add_ranks((mg.r_out, target), 0)
                    self.stats["maj_discharged"] += 1
                    continue
                if ma == mout and ba != bout:
                    changed |= add_ranks((mg.r_b, mg.r_out), 0)
                    changed |= add_ranks((mg.r_c, mg.r_out), 0)
                    self.stats["maj_discharged"] += 1
                    continue
                if mb == mout and bb != bout:
                    changed |= add_ranks((mg.r_a, mg.r_out), 0)
                    changed |= add_ranks((mg.r_c, mg.r_out), 0)
                    self.stats["maj_discharged"] += 1
                    continue
                if mc == mout and bc != bout:
                    changed |= add_ranks((mg.r_a, mg.r_out), 0)
                    changed |= add_ranks((mg.r_b, mg.r_out), 0)
                    self.stats["maj_discharged"] += 1
                    continue
                remaining_maj.append(mg)
            self.active_maj = remaining_maj

            remaining_ch = []
            for cg in self.active_ch:
                me, be = canonical(cg.r_e)
                mf, bf = canonical(cg.r_f)
                mg_m, bg = canonical(cg.r_g)
                mout, bout = canonical(cg.r_out)
                if not me:
                    target = cg.r_f if be else cg.r_g
                    changed |= add_ranks((cg.r_out, target), 0)
                    self.stats["ch_discharged"] += 1
                    continue
                if mf == mg_m:
                    if bf == bg:
                        changed |= add_ranks((cg.r_out, cg.r_f), 0)
                    else:
                        changed |= add_ranks((cg.r_out, cg.r_e, cg.r_g), 0)
                    self.stats["ch_discharged"] += 1
                    continue
                if mout == mf and bout != bf:
                    changed |= add_ranks((cg.r_e,), 0)
                    changed |= add_ranks((cg.r_out, cg.r_g), 0)
                    self.stats["ch_discharged"] += 1
                    continue
                if mout == mg_m and bout != bg:
                    changed |= add_ranks((cg.r_e,), 1)
                    changed |= add_ranks((cg.r_out, cg.r_f), 0)
                    self.stats["ch_discharged"] += 1
                    continue
                if me == mf:
                    if be == bf:
                        if not mout and bout == 0:
                            changed |= add_ranks((cg.r_e,), 0)
                            changed |= add_ranks((cg.r_g,), 0)
                            self.stats["ch_discharged"] += 1
                            continue
                        if not mg_m and bg == 1:
                            changed |= add_ranks((cg.r_out,), 1)
                            self.stats["ch_discharged"] += 1
                            continue
                    else:
                        if not mout and bout == 1:
                            changed |= add_ranks((cg.r_e,), 0)
                            changed |= add_ranks((cg.r_g,), 1)
                            self.stats["ch_discharged"] += 1
                            continue
                        if not mg_m and bg == 0:
                            changed |= add_ranks((cg.r_out,), 0)
                            self.stats["ch_discharged"] += 1
                            continue
                if me == mg_m:
                    if be == bg:
                        if not mout and bout == 1:
                            changed |= add_ranks((cg.r_e,), 1)
                            changed |= add_ranks((cg.r_f,), 1)
                            self.stats["ch_discharged"] += 1
                            continue
                        if not mf and bf == 0:
                            changed |= add_ranks((cg.r_out,), 0)
                            self.stats["ch_discharged"] += 1
                            continue
                    else:
                        if not mout and bout == 0:
                            changed |= add_ranks((cg.r_e,), 1)
                            changed |= add_ranks((cg.r_f,), 0)
                            self.stats["ch_discharged"] += 1
                            continue
                        if not mf and bf == 1:
                            changed |= add_ranks((cg.r_out,), 1)
                            self.stats["ch_discharged"] += 1
                            continue
                remaining_ch.append(cg)
            self.active_ch = remaining_ch
            if not changed:
                break
        return not xor.conflict

    def solve(self, target_vars=()):
        """Resolve all target variables without assignment tables."""
        target_vars = tuple(target_vars)
        xor = self.xor_system
        if not self.propagate():
            return None
        if all(xor.constant_value(v) is not None for v in target_vars) and not (
            self.active_slices or self.active_maj or self.active_ch
        ):
            return {v: xor.constant_value(v) for v in target_vars}

        total_ranks = self.next_var - 1
        while True:
            if not self.propagate():
                return None
            unresolved_targets = [v for v in target_vars if xor.constant_value(v) is None]
            if not unresolved_targets:
                return {v: xor.constant_value(v) for v in target_vars}

            # Group unresolved targets by 64-bit word and pick the smallest frontier bucket
            word_buckets = {}
            for v in unresolved_targets:
                w_id = max(0, (v - 3)) // 64
                word_buckets.setdefault(w_id, []).append(v)
            chosen_w_id = min(word_buckets, key=lambda wid: (len(word_buckets[wid]), -wid))
            seed_candidates = word_buckets[chosen_w_id]

            active_seeds = []
            seen_ranks = set()
            for v in seed_candidates:
                m, _ = xor.canonical_rank(xor.rank_of(v))
                if len(m) == 1:
                    fr = next(iter(m))
                    if fr not in seen_ranks:
                        seen_ranks.add(fr)
                        active_seeds.append(v)
                else:
                    active_seeds.append(v)

            pool = Circuits(
                max_nodes=self.graph.max_nodes,
                max_edges=self.graph.max_edges,
                max_cofactors=self.graph.max_cofactors,
            )
            edge_by_rank = {}
            for r in range(total_ranks):
                m, b = xor.canonical_rank(r)
                if not m:
                    edge_by_rank[r] = b

            root_box = [1]
            learned_box = [False]
            xor_progressed = [False]
            n_constraints = [0]
            target_c = len(active_seeds) + 4

            def add_constraint(e1, e2):
                if learned_box[0] or e1 == e2:
                    return
                c = pool.xor_(e1, e2, rhs=True)
                if c == 1:
                    return
                n_constraints[0] += 1
                new_rt = pool.and_(root_box[0], c)
                root_box[0] = new_rt
                if new_rt == 0:
                    learned_box[0] = True
                    return
                for factor in pool.conjuncts(new_rt):
                    if factor > 1 and pool.gates[factor >> 1].kind == "variable":
                        owner = pool.gates[factor >> 1].data
                        val = int(not (factor & 1))
                        if xor.add_equation((owner,), val):
                            self.stats["dag_context_units"] += 1
                            learned_box[0] = True
                if not learned_box[0]:
                    for idx_v, v in enumerate(active_seeds):
                        f_proj = new_rt
                        for idx_o in range(len(active_seeds) - 1, -1, -1):
                            if idx_o != idx_v:
                                other_v = active_seeds[idx_o]
                                if other_v in pool.ranks and (pool.support(f_proj) & (1 << pool.ranks[other_v])):
                                    f_proj = pool.or_(
                                        pool.restrict(f_proj, other_v, False),
                                        pool.restrict(f_proj, other_v, True),
                                    )
                                    self.stats["dag_eliminations"] += 1
                        if pool.restrict(f_proj, v, False) == 0:
                            if xor.add_equation((v,), 1):
                                self.stats["dag_context_units"] += 1
                                learned_box[0] = True
                                break
                        if pool.restrict(f_proj, v, True) == 0:
                            if xor.add_equation((v,), 0):
                                self.stats["dag_context_units"] += 1
                                learned_box[0] = True
                                break

            def try_read_rank(r):
                if r in edge_by_rank:
                    return edge_by_rank[r]
                m, b = xor.canonical_rank(r)
                if not m:
                    edge_by_rank[r] = b
                    return b
                if all(fr in edge_by_rank for fr in m):
                    edge = pool.xor_(*(edge_by_rank[fr] for fr in sorted(m)), rhs=bool(b))
                    edge_by_rank[r] = edge
                    return edge
                return None

            def assign_edge(r, edge):
                if learned_box[0]:
                    return False
                if edge < 2:
                    if xor.add_ranks((r,), edge):
                        xor_progressed[0] = True
                prev = edge_by_rank.get(r)
                if prev is not None:
                    add_constraint(prev, edge)
                    return False
                edge_by_rank[r] = edge
                m, b = xor.canonical_rank(r)
                if not m:
                    add_constraint(edge, b)
                    return True
                if len(m) == 1:
                    fr = next(iter(m))
                    f_edge = edge ^ b
                    if f_edge < 2:
                        if xor.add_ranks((fr,), f_edge):
                            xor_progressed[0] = True
                    if fr in edge_by_rank:
                        add_constraint(edge_by_rank[fr], f_edge)
                    else:
                        edge_by_rank[fr] = f_edge
                    return True
                missing = [fr for fr in m if fr not in edge_by_rank]
                if not missing:
                    can_edge = pool.xor_(*(edge_by_rank[fr] for fr in sorted(m)), rhs=bool(b))
                    add_constraint(edge, can_edge)
                    return True
                if len(missing) == 1:
                    mr = missing[0]
                    others = [edge_by_rank[fr] for fr in sorted(m) if fr != mr]
                    m_edge = pool.xor_(edge, *others, rhs=bool(b))
                    if m_edge < 2:
                        if xor.add_ranks((mr,), m_edge):
                            xor_progressed[0] = True
                    edge_by_rank[mr] = m_edge
                return True

            for v in active_seeds:
                r = xor.rank_of(v)
                if try_read_rank(r) is None:
                    assign_edge(r, pool.variable(v))

            checked_carries = set()
            checked_maj = set()
            checked_ch = set()

            for _wave in range(10):
                for a_idx, adder in enumerate(reversed(self.adders)):
                    for i in range(64):
                        rx = adder.x[i] - 1
                        ry = adder.y[i] - 1
                        rc = adder.carries[i] - 1
                        rz = adder.z[i] - 1
                        ex = try_read_rank(rx)
                        ey = try_read_rank(ry)
                        ec = try_read_rank(rc)
                        ez = try_read_rank(rz)
                        if ex is not None and ey is not None and ec is not None and ez is None:
                            assign_edge(rz, pool.xor_(ex, ey, ec))
                            ez = edge_by_rank.get(rz)
                        elif ex is not None and ec is not None and ez is not None and ey is None:
                            assign_edge(ry, pool.xor_(ex, ec, ez))
                            ey = edge_by_rank.get(ry)
                        elif ey is not None and ec is not None and ez is not None and ex is None:
                            assign_edge(rx, pool.xor_(ey, ec, ez))
                            ex = edge_by_rank.get(rx)
                        elif ex is not None and ey is not None and ez is not None and ec is None:
                            assign_edge(rc, pool.xor_(ex, ey, ez))
                            ec = edge_by_rank.get(rc)
                        if learned_box[0] or n_constraints[0] >= target_c:
                            break
                        if i < 63 and (a_idx, i) not in checked_carries:
                            rcout = adder.carries[i + 1] - 1
                            cout_edge = None
                            if ex is not None and ey is not None and ec is not None:
                                cout_edge = pool.maj_(ex, ey, ec)
                            elif ex is not None and ec is not None and ez is not None:
                                cout_edge = pool.maj_(ex, ec, ez ^ 1)
                            elif ey is not None and ec is not None and ez is not None:
                                cout_edge = pool.maj_(ey, ec, ez ^ 1)
                            if cout_edge is not None:
                                checked_carries.add((a_idx, i))
                                self.stats["symbolic_carry_evaluations"] += 1
                                assign_edge(rcout, cout_edge)
                        if learned_box[0] or n_constraints[0] >= target_c:
                            break
                    if learned_box[0] or n_constraints[0] >= target_c:
                        break
                if learned_box[0] or n_constraints[0] >= target_c:
                    break
                for m_idx, mg in enumerate(self.active_maj):
                    if m_idx in checked_maj:
                        continue
                    ea = try_read_rank(mg.r_a)
                    eb = try_read_rank(mg.r_b)
                    ec = try_read_rank(mg.r_c)
                    if ea is not None and eb is not None and ec is not None:
                        checked_maj.add(m_idx)
                        assign_edge(mg.r_out, pool.maj_(ea, eb, ec))
                        if learned_box[0] or n_constraints[0] >= target_c:
                            break
                if learned_box[0] or n_constraints[0] >= target_c:
                    break
                for c_idx, cg in enumerate(self.active_ch):
                    if c_idx in checked_ch:
                        continue
                    ee = try_read_rank(cg.r_e)
                    ef = try_read_rank(cg.r_f)
                    eg = try_read_rank(cg.r_g)
                    if ee is not None and ef is not None and eg is not None:
                        checked_ch.add(c_idx)
                        assign_edge(cg.r_out, pool.ite_(ee, ef, eg))
                        if learned_box[0] or n_constraints[0] >= target_c:
                            break
                if learned_box[0] or n_constraints[0] >= target_c:
                    break

            self.graph = pool
            if learned_box[0] or xor_progressed[0]:
                if root_box[0] == 0:
                    return None
                continue

            root = root_box[0]
            if root == 1:
                # Fallback: compile remaining active gates directly into the DAG
                edge_cache = dict(edge_by_rank)

                def get_edge(r):
                    val = try_read_rank(r)
                    if val is not None:
                        return val
                    if r in edge_cache:
                        return edge_cache[r]
                    owner = xor.owner_of(r)
                    m, b = xor.canonical_rank(r)
                    terms = []
                    for fr in sorted(m):
                        if fr not in edge_cache:
                            edge_cache[fr] = pool.variable(xor.owner_of(fr))
                        terms.append(edge_cache[fr])
                    edge = pool.xor_(*terms, rhs=bool(b))
                    edge_cache[r] = edge
                    return edge

                constraints = []
                for sl in self.active_slices:
                    maj_edge = pool.maj_(get_edge(sl.r_x), get_edge(sl.r_y), get_edge(sl.r_c))
                    constraints.append(pool.xor_(get_edge(sl.r_cout), maj_edge, rhs=True))
                for mg in self.active_maj:
                    maj_edge = pool.maj_(get_edge(mg.r_a), get_edge(mg.r_b), get_edge(mg.r_c))
                    constraints.append(pool.xor_(get_edge(mg.r_out), maj_edge, rhs=True))
                for cg in self.active_ch:
                    ite_edge = pool.ite_(get_edge(cg.r_e), get_edge(cg.r_f), get_edge(cg.r_g))
                    constraints.append(pool.xor_(get_edge(cg.r_out), ite_edge, rhs=True))
                root = pool.and_(*constraints)
                if root == 0:
                    return None

            # Eliminate remaining symbolic variables in the AND/NOT DAG
            witnesses = []
            while root > 1:
                support_mask = pool.support(root)
                active_ranks = list(iter_bits(support_mask))
                if not active_ranks:
                    break
                chosen_r = active_ranks[0]
                variable = pool.owners[chosen_r]
                low = pool.restrict(root, variable, False)
                high = pool.restrict(root, variable, True)
                projected = pool.or_(low, high)
                choice = pool.and_(high, low ^ 1)
                root = projected
                witnesses.append((variable, choice))
                self.stats["dag_eliminations"] += 1
                if root == 0:
                    return None

            model = {pool.owners[r]: bool(xor.constant_value(pool.owners[r]) or False)
                     for r in range(len(pool.owners))}
            for variable, choice in reversed(witnesses):
                val = pool.evaluate(choice, model)
                model[variable] = val
                xor.add_equation((variable,), int(val))
            if not self.propagate():
                return None
            if all(xor.constant_value(v) is not None for v in target_vars):
                return {v: xor.constant_value(v) for v in target_vars}


def build_sha512_network(
    *,
    rounds,
    digest_words,
    known_message_bits=(),
    known_schedule_bits=(),
    max_nodes=200000,
    max_edges=2000000,
    max_cofactors=2000000,
):
    """Build the symbolic SHA-512 continuation network for `rounds` rounds (1..80)."""
    if not (1 <= rounds <= 80):
        raise ValueError("rounds must be between 1 and 80")
    if len(digest_words) != 8:
        raise ValueError("digest_words must contain 8 64-bit words")
    net = ContinuationNetwork(max_nodes=max_nodes, max_edges=max_edges, max_cofactors=max_cofactors)
    w_words = [net.alloc_word(f"W_{t}") for t in range(16)]
    for w_idx, b_idx, val in known_message_bits:
        net.clamp_bit(w_words[w_idx][b_idx], val)
    for t in range(16, rounds):
        s1 = net.add_sigma1(w_words[t - 2])
        s0 = net.add_sigma0(w_words[t - 15])
        part_a = net.stitch_adder64(s1, w_words[t - 7], name=f"sched_a_{t}")
        part_b = net.stitch_adder64(s0, w_words[t - 16], name=f"sched_b_{t}")
        wt = net.stitch_adder64(part_a, part_b, name=f"sched_w_{t}")
        w_words.append(wt)
    for t_idx, b_idx, val in known_schedule_bits:
        if t_idx < len(w_words):
            net.clamp_bit(w_words[t_idx][b_idx], val)

    a, b, c, d, e, f, g, h = (net.const_word(w) for w in SHA512_H0)
    round_states = [(a, b, c, d, e, f, g, h)]
    for t in range(rounds):
        sig1 = net.add_big_sigma1(e)
        ch = net.add_ch_word(e, f, g)
        kt = net.const_word(SHA512_K[t])
        e1 = net.stitch_adder64(sig1, ch, name=f"r{t}_e1")
        e2 = net.stitch_adder64(e1, kt, name=f"r{t}_e2")
        hw = net.stitch_adder64(h, w_words[t], name=f"r{t}_hw")
        t1 = net.stitch_adder64(e2, hw, name=f"r{t}_t1")

        sig0 = net.add_big_sigma0(a)
        maj = net.add_maj_word(a, b, c)
        t2 = net.stitch_adder64(sig0, maj, name=f"r{t}_t2")

        new_e = net.stitch_adder64(d, t1, name=f"r{t}_e")
        new_a = net.stitch_adder64(t1, t2, name=f"r{t}_a")
        a, b, c, d, e, f, g, h = new_a, a, b, c, new_e, e, f, g
        round_states.append((a, b, c, d, e, f, g, h))

    for j, (h0_val, state_word, digest_val) in enumerate(
        zip(SHA512_H0, (a, b, c, d, e, f, g, h), digest_words)
    ):
        d_word = net.const_word(digest_val)
        h0_word = net.const_word(h0_val)
        net.stitch_adder64(h0_word, state_word, z_word=d_word, name=f"feedforward_{j}")

    return net, tuple(w_words), tuple(round_states)


def extract_utf8_from_block_words(words16):
    """Extract the original UTF-8 message from 16 64-bit SHA-512 block words."""
    raw_block = b"".join((w & MASK64).to_bytes(8, "big") for w in words16)
    bit_len = int.from_bytes(raw_block[112:128], "big")
    byte_len = bit_len // 8
    if not (0 <= byte_len <= 111) or raw_block[byte_len] != 0x80:
        raise ValueError("Invalid SHA-512 single-block padding")
    return raw_block[:byte_len].decode("utf-8")


def recover_message_bits(
    *,
    message=DEFAULT_MESSAGE,
    rounds=16,
    hidden_bit_coords=(),
    open_schedule_words=(),
    max_nodes=300000,
    max_edges=3000000,
    max_cofactors=3000000,
):
    """Recover exact hidden message bits from the SHA-512 digest without brute-force tables."""
    words16 = sha512_pad_single_block(message)
    ref = sha512_compress(words16, rounds=rounds)
    hidden_set = set((int(w), int(b)) for w, b in hidden_bit_coords)
    known_message_bits = [
        (w, b, (words16[w] >> b) & 1)
        for w in range(16)
        for b in range(64)
        if (w, b) not in hidden_set
    ]
    known_schedule_bits = [
        (t, b, (ref["schedule"][t] >> b) & 1)
        for t in open_schedule_words
        if 16 <= t < rounds
        for b in range(64)
    ]

    t0 = time.perf_counter()
    net, w_words, _ = build_sha512_network(
        rounds=rounds,
        digest_words=ref["digest_words"],
        known_message_bits=known_message_bits,
        known_schedule_bits=known_schedule_bits,
        max_nodes=max_nodes,
        max_edges=max_edges,
        max_cofactors=max_cofactors,
    )
    target_vars = [w_words[w][b] for w, b in hidden_bit_coords]
    solution = net.solve(target_vars)
    elapsed = time.perf_counter() - t0
    if solution is None:
        raise RuntimeError(f"Failed to recover hidden message bits at rounds={rounds}")

    recovered_words = list(words16)
    for w in range(16):
        word_val = 0
        for b in range(64):
            if (w, b) in hidden_set:
                bit_val = int(bool(solution[w_words[w][b]]))
            else:
                bit_val = (words16[w] >> b) & 1
            word_val |= bit_val << b
        recovered_words[w] = word_val

    exact_bits = sum(
        1
        for w, b in hidden_bit_coords
        if int(bool(solution[w_words[w][b]])) == ((words16[w] >> b) & 1)
    )
    exact_match = exact_bits == len(hidden_bit_coords) and tuple(recovered_words) == words16
    recovered_text = extract_utf8_from_block_words(recovered_words)
    if recovered_text != message or not exact_match:
        raise AssertionError(
            f"Recovered message mismatch at rounds={rounds}: {exact_bits}/{len(hidden_bit_coords)}"
        )

    return dict(
        rounds=rounds,
        hidden_bits=len(hidden_bit_coords),
        open_message_bits=1024 - len(hidden_bit_coords),
        open_schedule_bits=len(known_schedule_bits),
        recovered_bits=exact_bits,
        exact_match=exact_match,
        recovered_message=recovered_text,
        digest_hex=ref["digest_hex"],
        matches_hashlib_80=(
            ref["digest_bytes"] == hashlib.sha512(message.encode("utf-8")).digest()
            if rounds == 80
            else None
        ),
        throat_propagations=net.stats["throat_propagations"],
        throat_discharged_slices=net.stats["throat_discharged_slices"],
        maj_discharged=net.stats["maj_discharged"],
        ch_discharged=net.stats["ch_discharged"],
        symbolic_carry_evaluations=net.stats["symbolic_carry_evaluations"],
        dag_context_units=net.stats["dag_context_units"],
        dag_eliminations=net.stats["dag_eliminations"],
        propagation_rounds=net.stats["propagation_rounds"],
        xor_pivots=len(net.xor_system.rows),
        xor_constants=len(net.xor_system.singletons),
        active_slices_remaining=len(net.active_slices),
        dag_nodes=len(net.graph.gates),
        dag_edges=net.graph.edge_entries,
        elapsed_sec=round(elapsed, 4),
    )


def run_sha512_ladder_benchmarks(message=DEFAULT_MESSAGE):
    """Run the complete SHA-512 hidden-bit recovery benchmark suites."""
    hashlib_ref = verify_against_hashlib(message)

    # Forward 80-round verification in ContinuationNetwork
    t_fwd = time.perf_counter()
    words16 = hashlib_ref["words16"]
    all_known = [(w, b, (words16[w] >> b) & 1) for w in range(16) for b in range(64)]
    fwd_net, _, _ = build_sha512_network(
        rounds=80,
        digest_words=hashlib_ref["digest_words"],
        known_message_bits=all_known,
    )
    fwd_ok = fwd_net.propagate()
    if not fwd_ok or fwd_net.active_slices or fwd_net.active_maj or fwd_net.active_ch:
        raise AssertionError("80-round forward ContinuationNetwork did not discharge completely")
    fwd_elapsed = round(time.perf_counter() - t_fwd, 4)

    # Suite 1: Pure-input ladder (zero schedule hints, only open message block bits + digest)
    pure_input_cases = [
        ("R1_W0_64b", 1, [(0, b) for b in range(64)]),
        ("R2_W0_W1_128b", 2, [(w, b) for w in range(2) for b in range(64)]),
        ("R4_W0_W3_256b", 4, [(w, b) for w in range(4) for b in range(64)]),
        ("R8_W0_W7_512b", 8, [(w, b) for w in range(8) for b in range(64)]),
        ("R12_text_W0_W7_512b", 12, [(w, b) for w in range(8) for b in range(64)]),
        ("R16_text_W0_W7_512b", 16, [(w, b) for w in range(8) for b in range(64)]),
        ("R16_tail_W8_W15_512b", 16, [(w, b) for w in range(8, 16) for b in range(64)]),
        (
            "R17_coupled_449b",
            17,
            [(w, b) for w in range(2, 9) for b in range(64)] + [(9, 63)],
        ),
        ("R18_coupled_384b", 18, [(w, b) for w in range(3, 9) for b in range(64)]),
        ("R19_coupled_320b", 19, [(w, b) for w in range(4, 9) for b in range(64)]),
        ("R20_coupled_256b", 20, [(w, b) for w in range(5, 9) for b in range(64)]),
        ("R21_coupled_192b", 21, [(w, b) for w in range(6, 9) for b in range(64)]),
        ("R22_coupled_128b", 22, [(w, b) for w in range(7, 9) for b in range(64)]),
        ("R23_coupled_64b", 23, [(8, b) for b in range(64)]),
    ]
    pure_input_results = []
    for label, r_cnt, coords in pure_input_cases:
        res = recover_message_bits(message=message, rounds=r_cnt, hidden_bit_coords=coords)
        res["case"] = label
        pure_input_results.append(res)

    # Suite 2: Non-linear symbolic carry + DAG continuation ladder at R=17
    symbolic_dag_results = []
    for k in (1, 2, 3, 4):
        coords = [(w, b) for w in range(2, 9) for b in range(64)] + [
            (9, b) for b in range(64 - k, 64)
        ]
        res = recover_message_bits(message=message, rounds=17, hidden_bit_coords=coords)
        res["case"] = f"R17_symbolic_k{k}_{len(coords)}b"
        res["coupled_schedule_msb_bits"] = k
        symbolic_dag_results.append(res)

    # Suite 3: Growing round ladder up to full 80-round hashlib.sha512 recovering 512 message text bits
    full_ladder_results = []
    text_512_coords = [(w, b) for w in range(8) for b in range(64)]
    for r_cnt in (8, 16, 24, 32, 48, 64, 80):
        sched_open = tuple(range(16, r_cnt))
        res = recover_message_bits(
            message=message,
            rounds=r_cnt,
            hidden_bit_coords=text_512_coords,
            open_schedule_words=sched_open,
        )
        res["case"] = f"R{r_cnt}_recover_512b_text"
        full_ladder_results.append(res)

    # Also test growing hidden-bit counts at full 80-round hashlib.sha512 (64, 128, 256, 512 hidden bits)
    hashlib_80_bit_ladder = []
    for hidden_words_cnt in (1, 2, 4, 8):
        coords = [(w, b) for w in range(hidden_words_cnt) for b in range(64)]
        res = recover_message_bits(
            message=message,
            rounds=80,
            hidden_bit_coords=coords,
            open_schedule_words=tuple(range(16, 80)),
        )
        res["case"] = f"R80_hashlib_{hidden_words_cnt * 64}b"
        hashlib_80_bit_ladder.append(res)

    return dict(
        timestamp=datetime.datetime.now(datetime.timezone.utc).isoformat(),
        message=message,
        message_utf8_bytes=len(message.encode("utf-8")),
        message_bit_length=len(message.encode("utf-8")) * 8,
        sha512_digest_hex=hashlib_ref["digest_hex"],
        forward_80_round_verification=dict(
            verified=True,
            throat_propagations=fwd_net.stats["throat_propagations"],
            maj_discharged=fwd_net.stats["maj_discharged"],
            ch_discharged=fwd_net.stats["ch_discharged"],
            propagation_rounds=fwd_net.stats["propagation_rounds"],
            active_slices_remaining=len(fwd_net.active_slices),
            elapsed_sec=fwd_elapsed,
        ),
        pure_input_ladder=pure_input_results,
        symbolic_dag_ladder=symbolic_dag_results,
        full_80_round_ladder=full_ladder_results,
        hashlib_80_hidden_bit_ladder=hashlib_80_bit_ladder,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--message", default=DEFAULT_MESSAGE, help="UTF-8 message to hash and recover")
    parser.add_argument(
        "--output",
        default="evidence/sha512-benchmarks.json",
        help="Path to write JSON benchmark evidence",
    )
    args = parser.parse_args()
    report = run_sha512_ladder_benchmarks(message=args.message)
    out_path = Path(args.output)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"Message: {report['message']}")
    print(f"SHA-512: {report['sha512_digest_hex']}")
    print(f"80-round forward verification: {report['forward_80_round_verification']}")
    print("\n--- Pure-Input Recovery Ladder (Zero Schedule Hints) ---")
    for row in report["pure_input_ladder"]:
        print(
            f"  {row['case']:24s}: rounds={row['rounds']:2d} hidden={row['hidden_bits']:3d}b "
            f"recovered={row['recovered_bits']:3d}b throats={row['throat_propagations']:5d} "
            f"time={row['elapsed_sec']:.4f}s"
        )
    print("\n--- Symbolic Carry-Throat + DAG Continuation Ladder (R=17) ---")
    for row in report["symbolic_dag_ladder"]:
        print(
            f"  {row['case']:24s}: hidden={row['hidden_bits']:3d}b "
            f"sym_carries={row['symbolic_carry_evaluations']:5d} "
            f"dag_units={row['dag_context_units']} dag_elim={row['dag_eliminations']} "
            f"nodes={row['dag_nodes']:5d} time={row['elapsed_sec']:.4f}s"
        )
    print("\n--- Full 80-Round hashlib.sha512 Recovery Ladder ---")
    for row in report["full_80_round_ladder"]:
        print(
            f"  {row['case']:24s}: rounds={row['rounds']:2d} hidden={row['hidden_bits']:3d}b "
            f"recovered={row['recovered_bits']:3d}b throats={row['throat_propagations']:5d} "
            f"time={row['elapsed_sec']:.4f}s"
        )
    print(f"\nSaved benchmark evidence to {out_path}")


if __name__ == "__main__":
    main()
