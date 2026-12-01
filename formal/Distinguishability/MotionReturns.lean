import Distinguishability.Dynamics

namespace Distinguishability

/- One named coordinate. The vector law is its componentwise product.
   Integer coefficients make the composition statement independent of any
   floating-point implementation. The integral interpretation is documented
   separately; this theorem does not compute Newtonian force integrals. -/
structure MotionMoments where
  duration : Int
  velocityChange : Int
  displacement : Int
deriving DecidableEq

def MotionMoments.apply (a : MotionMoments) (s : Int × Int) : Int × Int :=
  (s.1 + a.duration * s.2 + a.displacement, s.2 + a.velocityChange)

def MotionMoments.then (a b : MotionMoments) : MotionMoments :=
  ⟨a.duration + b.duration, a.velocityChange + b.velocityChange,
   a.displacement + b.duration * a.velocityChange + b.displacement⟩

theorem motion_moments_compose (a b : MotionMoments) (s : Int × Int) :
    (a.then b).apply s = b.apply (a.apply s) := by
  cases a; cases b; cases s
  simp [MotionMoments.then, MotionMoments.apply, Int.add_mul, Int.mul_add,
    Int.add_assoc, Int.add_comm, Int.add_left_comm]

theorem motion_moments_associative (a b c : MotionMoments) :
    (a.then b).then c = a.then (b.then c) := by
  cases a; cases b; cases c
  simp [MotionMoments.then, Int.add_mul, Int.mul_add,
    Int.add_assoc, Int.add_comm, Int.add_left_comm]

theorem zero_impulse_can_retain_transport :
    (MotionMoments.then (MotionMoments.then ⟨0, 1, 0⟩ ⟨1, 0, 0⟩)
      ⟨0, -1, 0⟩).apply (0, 0) = (1, 0) := by decide

end Distinguishability
