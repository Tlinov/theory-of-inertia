import Distinguishability.MicroscopicEnergy

namespace Distinguishability

structure FractionContact where
  numerator : Bool
  denominator : Bool
  deriving DecidableEq

def fractionTurn (p : FractionContact) : FractionContact :=
  ⟨p.denominator, !p.numerator⟩

theorem fraction_turn_four (p : FractionContact) :
    fractionTurn (fractionTurn (fractionTurn (fractionTurn p))) = p := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem fraction_turn_shift_inward :
    fractionTurn ⟨true,false⟩ = ⟨false,false⟩ := rfl

theorem fraction_turn_shift_outward :
    fractionTurn ⟨false,true⟩ = ⟨true,true⟩ := rfl

theorem fraction_turn_radial_carry :
    fractionTurn (fractionTurn ⟨false,false⟩) = ⟨true,true⟩ := rfl

theorem fraction_turn_radial_hold :
    fractionTurn (fractionTurn ⟨true,true⟩) = ⟨false,false⟩ := rfl

/- A settled ring is true at AA and false at BB. The tail is older.
   This is the settled admission rule; the four quarter turns above refine
   the AA/BB updates without supplying a sender's scale. -/
def radialStrike : List Bool → List Bool × Bool
  | [] => ([], true)
  | false :: older =>
    let result := radialStrike older
    (true :: result.1, result.2)
  | true :: older =>
    if false ∈ older then (false :: older, false) else (true :: older, true)

theorem radial_youngest_front_is_retained (older : List Bool) (pit : false ∈ older) :
    radialStrike (true :: older) = (false :: older, false) := by
  simp [radialStrike,pit]

theorem radial_return_passes_to_older (older : List Bool) :
    radialStrike (false :: older) =
      (true :: (radialStrike older).1, (radialStrike older).2) := rfl

theorem radial_strike_preserves_rings (rings : List Bool) :
    (radialStrike rings).1.length = rings.length := by
  induction rings with
  | nil => rfl
  | cons ring older ih =>
    cases ring
    · simpa [radialStrike] using congrArg Nat.succ ih
    · simp only [radialStrike]
      split <;> simp

theorem radial_two_arrivals_close :
    radialStrike [true,false] = ([false,false],false) ∧
    radialStrike [false,false] = ([true,true],true) := by decide

/- The admission moves a tagged continuation into a retained word. The
   output on closure is that same whole word, with no discarded caller. -/
theorem radial_admission_preserves_owners (held pending : List α) (arrived : α) :
    (held ++ arrived :: pending).Perm ((held ++ [arrived]) ++ pending) := by
  simp

theorem radial_release_preserves_owners (held outgoing : List α) :
    (held ++ outgoing).Perm (outgoing ++ held) := List.perm_append_comm

theorem radial_circulation_preserves_owners (arrived : α) (held : List α) :
    (arrived :: held).Perm (held ++ [arrived]) := by
  have h : ([arrived] ++ held).Perm (held ++ [arrived]) := List.perm_append_comm
  simpa using h

/- Work of an open, reorganizing word includes the measured change of
   mutual incidence. No fixed rest width or carrier price is assumed. -/
theorem spatial_retention_work (w z l m p0 p1 p2 p3 q0 q1 q2 q3 : Int)
    (before : 2*w*w-(p0*p0+p1*p1+p2*p2+p3*p3)=2*l)
    (after : 2*z*z-(q0*q0+q1*q1+q2*q2+q3*q3)=2*m) :
    2*(z-w)*(z+w)=(q0-p0)*(q0+p0)+(q1-p1)*(q1+p1)+
      (q2-p2)*(q2+p2)+(q3-p3)*(q3+p3)+2*(m-l) := by grind

theorem radial_absorption_changes_rest_incidence :
    (4:Int)^2=16 ∧ 5^2-(1^2+(-1)^2)/2=24 ∧ 24≠16 := by decide

end Distinguishability
