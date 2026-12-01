import Distinguishability.IncidenceReturns

namespace Distinguishability

/- A private cut advances by one half-return. Its stop is either the seam
   or the first undelivered external obligation. The stop is part of the
   reached state, and must be recomputed after a real external event. -/
def privateCutStep (stop cut : Nat) : Nat := min (cut + 1) stop

def privateCutRun (stop cut : Nat) : Nat → Nat
  | 0 => cut
  | n+1 => privateCutStep stop (privateCutRun stop cut n)

theorem private_cut_fold (stop cut count : Nat) (valid : cut ≤ stop) :
    privateCutRun stop cut count = min (cut + count) stop := by
  induction count with
  | zero => simp [privateCutRun, Nat.min_eq_left valid]
  | succ n ih =>
    simp only [privateCutRun, privateCutStep, ih]
    omega

theorem private_cut_composition (stop cut first second : Nat) (valid : cut ≤ stop) :
    privateCutRun stop (privateCutRun stop cut first) second =
      privateCutRun stop cut (first + second) := by
  have bounded : privateCutRun stop cut first ≤ stop := by
    rw [private_cut_fold stop cut first valid]
    exact Nat.min_le_right _ _
  rw [private_cut_fold stop _ second bounded,
      private_cut_fold stop cut first valid,
      private_cut_fold stop cut (first + second) valid]
  omega

/- Decoding includes owner identities, the ordered pending suffix, the
   returned prefix and the possible first-swap residue. The theorem applies
   to the complete decoder, rather than merely a visible bit or a count. -/
theorem decoded_private_cut_fold (decode : Nat → α) (stop cut count : Nat)
    (valid : cut ≤ stop) :
    decode (privateCutRun stop cut count) = decode (min (cut + count) stop) := by
  rw [private_cut_fold stop cut count valid]

theorem undelivered_cut_stays_open (stop count : Nat) :
    privateCutRun stop stop count = stop := by
  rw [private_cut_fold stop stop count (Nat.le_refl stop)]
  omega

/- Held words wait at their individual seams. A parent's return occurs
   after all these actual component returns, at their maximum depth. -/
theorem concurrent_returns_closed (left right : Nat) :
    (min (max left right) left, min (max left right) right) = (left, right) := by
  simp [Nat.min_eq_right (Nat.le_max_left left right),
        Nat.min_eq_right (Nat.le_max_right left right)]

theorem concurrent_returns_not_early (left right cut : Nat)
    (closed : min cut left = left ∧ min cut right = right) :
    max left right ≤ cut := by omega

def pairedReturn (left : α → α) (right : β → β) (s : α × β) : α × β :=
  (left s.1, right s.2)

theorem quiet_components_compose (left : α → α) (right : β → β)
    (count : Nat) (s : α × β) :
    advance (pairedReturn left right) count s =
      (advance left count s.1, advance right count s.2) := by
  induction count with
  | zero => rfl
  | succ n ih => simp only [advance, ih, pairedReturn]

/- A local guard must establish equality on every reached state before the
   boundary. Agreement at the endpoints alone is insufficient. -/
theorem guarded_prefix_continuation (actual compiled : α → α) (s : α) (count : Nat) :
    (∀ k, k < count → actual (advance actual k s) = compiled (advance actual k s)) →
    advance actual count s = advance compiled count s := by
  induction count with
  | zero => intro _; rfl
  | succ n ih =>
    intro same
    have previous := ih (fun k hk => same k (Nat.lt_trans hk (Nat.lt_succ_self n)))
    simp only [advance]
    rw [← previous]
    exact same n (Nat.lt_succ_self n)

end Distinguishability
