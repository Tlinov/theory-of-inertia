import Distinguishability.PeriodBody

namespace Distinguishability

/- A received directed difference is paired with the passages on both sides
   of its encounter. These are the executor's two actual half returns. -/
def pairedReturnWork (before after : Int) : Int :=
  (after - before) * (before + after)

theorem paired_return_work_is_square_difference (before after : Int) :
    pairedReturnWork before after = after * after - before * before := by
  simp only [pairedReturnWork, Int.sub_mul, Int.mul_add]
  have cross := Int.mul_comm after before
  omega

def returnWorkPath (first : Int) : List Int → Int
  | [] => 0
  | next :: rest => pairedReturnWork first next + returnWorkPath next rest

theorem counted_work_path_telescopes (first : Int) (rest : List Int) :
    returnWorkPath first rest = pathEnd first rest * pathEnd first rest - first * first := by
  induction rest generalizing first with
  | nil => simp [returnWorkPath, pathEnd]
  | cons next rest ih =>
    simp only [returnWorkPath, pathEnd, paired_return_work_is_square_difference, ih]
    omega

theorem closed_momentum_excursion_returns_work (first : Int) (rest : List Int)
    (closed : pathEnd first rest = first) : returnWorkPath first rest = 0 := by
  rw [counted_work_path_telescopes, closed]
  omega

/- Phase is a retained part of the gate. Dropping it would turn the integer
   displacement into an incorrect smooth acceleration at small counts. -/
theorem impulse_changes_phase_resolved_transport
    (mass before after stepBefore stepAfter phaseBefore phaseAfter impulse : Int)
    (old : mass * stepBefore + phaseBefore = before)
    (new : mass * stepAfter + phaseAfter = after)
    (received : after - before = impulse) :
    mass * (stepAfter - stepBefore) + (phaseAfter - phaseBefore) = impulse := by
  simp only [Int.mul_sub]
  omega

theorem two_half_return_gate_balance (children phase oldPassages newPassages : Nat)
    (positive : 0 < children) :
    ((phase + oldPassages + newPassages) / (2 * children)) * (2 * children) +
       (phase + oldPassages + newPassages) % (2 * children) = phase + oldPassages + newPassages := by
  have := retained_transport_residue (2 * children) (phase + oldPassages + newPassages) (by omega)
  exact this.1

/- Relative clock rates and directed returns are measured separately. This
   exact product identity retains the clock-change term in acceleration. -/
theorem relational_velocity_change (rateBefore rateAfter momentumBefore momentumAfter : Int) :
    2 * (rateAfter * momentumAfter - rateBefore * momentumBefore) =
    (rateBefore + rateAfter) * (momentumAfter - momentumBefore) +
    (momentumBefore + momentumAfter) * (rateAfter - rateBefore) := by
  simp only [Int.add_mul, Int.mul_sub]
  have h₀ := Int.mul_comm momentumBefore rateAfter
  have h₁ := Int.mul_comm momentumBefore rateBefore
  have h₂ := Int.mul_comm momentumAfter rateAfter
  have h₃ := Int.mul_comm momentumAfter rateBefore
  omega

/- Native FIFO storage has two slots because each reciprocal pair starts
   with two owned envelopes and a local exchange moves exactly one of them. -/
theorem reciprocal_return_capacity (outgoing incoming : Nat)
    (closed : outgoing + incoming = 2) (enabled : 0 < incoming) :
    outgoing < 2 ∧ (outgoing + 1) + (incoming - 1) = 2 := by
  omega

/- A fixed count assigned to each newly opened participant cannot equal
   its work in every already moving return word. -/
theorem no_fixed_work_per_new_open_return (cost : Int) :
    ¬ (∀ p : Int, pairedReturnWork p (p+1)=cost) := by
  intro fixed
  have first := fixed 0
  have second := fixed 1
  simp [pairedReturnWork] at first second
  omega

end Distinguishability
