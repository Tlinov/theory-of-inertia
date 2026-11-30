"""Tests for direct XOR substitution, 64-bit carry-throat adders, and SHA-512 message recovery."""
import hashlib
import unittest

from sha512_continuations import (
    DEFAULT_MESSAGE,
    MASK64,
    ContinuationNetwork,
    build_sha512_network,
    extract_utf8_from_block_words,
    recover_message_bits,
    sha512_compress,
    sha512_pad_single_block,
    verify_against_hashlib,
)


class Sha512ContinuationsTest(unittest.TestCase):
    def test_fips180_4_matches_hashlib_sha512(self):
        messages = (
            DEFAULT_MESSAGE,
            "",
            "abc",
            "sat-continuations: XOR + 64-bit carry throats",
        )
        for msg in messages:
            ref = verify_against_hashlib(msg)
            self.assertEqual(ref["digest_hex"], hashlib.sha512(msg.encode("utf-8")).hexdigest())
            self.assertEqual(extract_utf8_from_block_words(ref["words16"]), msg)

    def test_80_round_forward_continuation_network_discharges_all_throats(self):
        ref = verify_against_hashlib(DEFAULT_MESSAGE)
        words16 = ref["words16"]
        known = [(w, b, (words16[w] >> b) & 1) for w in range(16) for b in range(64)]
        net, _, _ = build_sha512_network(
            rounds=80,
            digest_words=ref["digest_words"],
            known_message_bits=known,
        )
        self.assertTrue(net.propagate())
        self.assertEqual(len(net.active_slices), 0)
        self.assertEqual(len(net.active_maj), 0)
        self.assertEqual(len(net.active_ch), 0)

    def test_stitch_adder64_forward_and_backward_carry_throat_decoupling(self):
        pairs = (
            (0x6A09E667F3BCC908, 0xBB67AE8584CAA73B),
            (0xFFFFFFFFFFFFFFFF, 0x0000000000000001),
            (0x123456789ABCDEF0, 0xFEDCBA9876543210),
        )
        for x_val, y_val in pairs:
            z_val = (x_val + y_val) & MASK64

            # Forward addition: x + y -> z
            net_fwd = ContinuationNetwork()
            x_w = net_fwd.const_word(x_val)
            y_w = net_fwd.const_word(y_val)
            z_w = net_fwd.stitch_adder64(x_w, y_w, name="fwd")
            sol_fwd = net_fwd.solve(z_w)
            self.assertIsNotNone(sol_fwd)
            got_z = sum(int(bool(sol_fwd[z_w[b]])) << b for b in range(64))
            self.assertEqual(got_z, z_val)
            self.assertEqual(len(net_fwd.active_slices), 0)

            # Backward recovery across carry throats: z - y -> x
            net_rev = ContinuationNetwork()
            x_unknown = net_rev.alloc_word("x")
            y_const = net_rev.const_word(y_val)
            z_const = net_rev.const_word(z_val)
            net_rev.stitch_adder64(x_unknown, y_const, z_word=z_const, name="rev")
            sol_rev = net_rev.solve(x_unknown)
            self.assertIsNotNone(sol_rev)
            got_x = sum(int(bool(sol_rev[x_unknown[b]])) << b for b in range(64))
            self.assertEqual(got_x, x_val)
            self.assertEqual(len(net_rev.active_slices), 0)

    def test_carry_throat_dual_and_sum_carry_rules(self):
        # Dual carry throat: x_0 = ~c_1 forces y_0 = c_1 and c_0 = c_1
        net = ContinuationNetwork()
        x = net.alloc_word("x")
        y = net.alloc_word("y")
        z = net.alloc_word("z")
        net.stitch_adder64(x, y, z_word=z, name="dual_test")
        c1 = net.adders[0].carries[1]
        # Since c_0 = 0, forcing x_0 = ~c_1 must force c_1 = 0, x_0 = 1, y_0 = 0, z_0 = 1
        net.xor_system.add_equation((x[0], c1), 1)
        self.assertTrue(net.propagate())
        self.assertEqual(net.xor_system.constant_value(c1), False)
        self.assertEqual(net.xor_system.constant_value(x[0]), True)
        self.assertEqual(net.xor_system.constant_value(y[0]), False)
        self.assertEqual(net.xor_system.constant_value(z[0]), True)

    def test_pure_input_sha512_recovery_ladder(self):
        cases = (
            (1, [(0, b) for b in range(64)]),
            (2, [(w, b) for w in range(2) for b in range(64)]),
            (4, [(w, b) for w in range(4) for b in range(64)]),
            (8, [(w, b) for w in range(8) for b in range(64)]),
            (12, [(w, b) for w in range(8) for b in range(64)]),
            (16, [(w, b) for w in range(8) for b in range(64)]),
            (17, [(w, b) for w in range(2, 9) for b in range(64)] + [(9, 63)]),
            (20, [(w, b) for w in range(5, 9) for b in range(64)]),
            (23, [(8, b) for b in range(64)]),
        )
        for rounds, coords in cases:
            res = recover_message_bits(
                message=DEFAULT_MESSAGE,
                rounds=rounds,
                hidden_bit_coords=coords,
            )
            self.assertTrue(res["exact_match"])
            self.assertEqual(res["recovered_bits"], len(coords))
            self.assertEqual(res["recovered_message"], DEFAULT_MESSAGE)

    def test_symbolic_dag_carry_throat_recovery_r17(self):
        coords = [(w, b) for w in range(2, 9) for b in range(64)] + [(9, 62), (9, 63)]
        res = recover_message_bits(
            message=DEFAULT_MESSAGE,
            rounds=17,
            hidden_bit_coords=coords,
        )
        self.assertTrue(res["exact_match"])
        self.assertEqual(res["recovered_bits"], 450)
        self.assertEqual(res["recovered_message"], DEFAULT_MESSAGE)
        self.assertGreater(res["symbolic_carry_evaluations"], 0)
        self.assertGreater(res["dag_context_units"], 0)

    def test_full_80_round_hashlib_sha512_recovery(self):
        coords = [(w, b) for w in range(8) for b in range(64)]
        res = recover_message_bits(
            message=DEFAULT_MESSAGE,
            rounds=80,
            hidden_bit_coords=coords,
            open_schedule_words=tuple(range(16, 80)),
        )
        self.assertTrue(res["exact_match"])
        self.assertTrue(res["matches_hashlib_80"])
        self.assertEqual(res["recovered_bits"], 512)
        self.assertEqual(res["recovered_message"], DEFAULT_MESSAGE)


if __name__ == "__main__":
    result = unittest.TextTestRunner(verbosity=2).run(
        unittest.defaultTestLoader.loadTestsFromTestCase(Sha512ContinuationsTest)
    )
    raise SystemExit(0 if result.wasSuccessful() else 1)
