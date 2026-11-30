from fractions import Fraction as Q
import random
import unittest

from physics.motion_returns import (
    MotionAction, MotionState, ReachedMotion, compose_responses,
)


class MotionReturnTests(unittest.TestCase):
    def test_impulse_cancellation_retains_transport(self):
        keys = ('A.x', 'B.x', 'C.x')
        start = MotionState(keys, (0, 1, 3), (0, 0, 0))
        first = MotionAction(keys, 0, (1, -1, 0), (0, 0, 0))
        coast = MotionAction(keys, 1, (0, 0, 0), (0, 0, 0))
        last = MotionAction(keys, 0, (-1, 1, 0), (0, 0, 0))
        full = first.then(coast).then(last)
        self.assertEqual(full.velocity_change, (0, 0, 0))
        self.assertEqual(full.displacement, (1, -1, 0))
        self.assertEqual(full.apply(start).position, (1, 0, 3))
        self.assertNotEqual(full.apply(start), coast.apply(start))

    def test_composition_preserves_every_named_coordinate(self):
        rng = random.Random(20261103)
        keys = tuple(f'{body}.{axis}' for body in 'ABC' for axis in 'xyz')
        number = lambda: Q(rng.randrange(-30, 31), rng.randrange(1, 13))
        for _ in range(80):
            start = MotionState(keys, tuple(number() for _ in keys), tuple(number() for _ in keys))
            actions = [MotionAction(keys, abs(number()), tuple(number() for _ in keys),
                                    tuple(number() for _ in keys)) for _ in range(3)]
            a, b, c = actions
            self.assertEqual(a.then(b).apply(start), b.apply(a.apply(start)))
            self.assertEqual(a.then(b).then(c), a.then(b.then(c)))
            count = rng.randrange(25)
            literal = start
            for _ in range(count):
                literal = a.apply(literal)
            self.assertEqual(a.repeated_affine_action(count).apply(start), literal)

    def test_response_reads_the_shared_changed_state(self):
        keys = ('A.x', 'B.x', 'C.x')
        start = MotionState(keys, (0, 1, 3), (0, 0, 0))
        seen = []
        def law(state):
            seen.append(state)
            # A test of state dependency, not an invented gravitational law.
            j = state.position[2]-state.position[0]
            return ReachedMotion(state, MotionAction(keys, 1, (j, 0, -j), (j/2, 0, -j/2)))
        paired = compose_responses(law, law)(start)
        self.assertEqual(len(seen), 2)
        self.assertNotEqual(seen[0], seen[1])
        left = law(start)
        right = law(left.apply(start))
        self.assertEqual(paired.apply(start), right.apply(left.apply(start)))
        with self.assertRaisesRegex(ValueError, 'changed input cut'):
            left.apply(left.apply(start))
        self.assertNotEqual(left.action.repeated_affine_action(2).apply(start), paired.apply(start))

    def test_mass_weighted_moments_compose(self):
        keys = ('A.x', 'B.x', 'C.x')
        masses = (2, 3, 5)
        first = MotionAction(keys, Q(3, 7), (3, -2, 0), (5, 0, -2))
        second = MotionAction(keys, Q(5, 11), (0, 5, -3), (3, -2, 0))
        folded = first.then(second).repeated_affine_action(23)
        self.assertEqual(sum(m*j for m,j in zip(masses, folded.velocity_change)), 0)
        self.assertEqual(sum(m*k for m,k in zip(masses, folded.displacement)), 0)


if __name__ == '__main__':
    unittest.main()
