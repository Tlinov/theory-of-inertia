import Distinguishability.QuantumFromPeriods

namespace Distinguishability

/-- A trace stores the relative phase at an actual encounter. The identifier of
    a contact is not part of the match. Both phases use a common subdivision. -/
def echoPhaseMatches (period oldRotor oldContact rotor contact : Nat) : Bool :=
  modPhaseDiff period oldContact oldRotor == modPhaseDiff period contact rotor

theorem echo_contact_origin_invariance (p a b c d first second : Nat) (hp : 0 < p) :
    echoPhaseMatches p (a+first) (b+first) (c+second) (d+second) =
      echoPhaseMatches p a b c d := by
  simp only [echoPhaseMatches, internal_rigidity_under_external_rotation _ _ _ _ hp]

inductive EchoCandidates where
  | absent | single (port : Bool) | both
  deriving DecidableEq, Repr

def eligibleEcho : Bool → Bool → EchoCandidates
  | false,false => .absent
  | true,false => .single false
  | false,true => .single true
  | true,true => .both

def renameEcho : EchoCandidates → EchoCandidates
  | .single p => .single (!p)
  | other => other

theorem echo_candidates_equivariant (x y : Bool) :
    eligibleEcho y x = renameEcho (eligibleEcho x y) := by cases x <;> cases y <;> decide

/-- If the complete input is unchanged by exchanging two ready contacts, an
    equivariant deterministic selector cannot name exactly one of them. -/
theorem symmetric_release_has_no_unique_address (choose : Bool → Bool → Bool)
    (both : Bool) : choose both both ≠ !(choose both both) := by
  cases choose both both <;> decide

theorem no_total_equivariant_contact_choice :
    ¬ ∃ choose : Bool → Bool → Bool, ∀ left right, choose right left = !(choose left right) := by
  rintro ⟨choose,equivariant⟩
  exact symmetric_release_has_no_unique_address choose true (equivariant true true)

theorem history_breaks_address_tie :
    eligibleEcho (echoPhaseMatches 3 0 0 1 1) (echoPhaseMatches 3 0 1 1 1) = .single false ∧
    eligibleEcho (echoPhaseMatches 3 0 1 1 1) (echoPhaseMatches 3 0 0 1 1) = .single true ∧
    eligibleEcho (echoPhaseMatches 3 0 0 1 1) (echoPhaseMatches 3 0 0 1 1) = .both := by
  decide

/-- Every contact word of the abstract rotor can be run on the translated
    five-position packet, including words with repeated or inverted arms. -/
theorem minimal_packet_replays_contact_history (m origin : Nat) (word : List Q8) (start : Q8) :
    let a := bvecRotRightIter origin (minimalPacketA m)
    let b := bvecRotRightIter origin (minimalPacketB m)
    word.foldl (fun s g => f2ExtMul (ringBilinearForm (m+7)) s (ringQ8Embed a b g))
      (ringQ8Embed a b start) = ringQ8Embed a b (word.foldl q8Mul start) := by
  let a := bvecRotRightIter origin (minimalPacketA m)
  let b := bvecRotRightIter origin (minimalPacketB m)
  have hg : generatesRingQ8 a b = true := (minimal_3d_packet_all_n_ge_7_and_shifts m origin).1
  have hm := (generatesRingQ8_subgroup_isomorphism a b hg).2.2.2.2.2.1
  change word.foldl (fun s g => f2ExtMul _ s (ringQ8Embed a b g))
    (ringQ8Embed a b start) = ringQ8Embed a b (word.foldl q8Mul start)
  induction word generalizing start with
  | nil => rfl
  | cons g tail ih => simp only [List.foldl_cons, hm]; exact ih (q8Mul start g)

/-- Merely changing the duration selected as the reference multiplies both
    dimensionless periods by the same factor. Light has two signed readings. -/
theorem light_standard_preserves_ratios (a b reference : Rat) (hb : 0 < b) (hr : 0 < reference) :
    (a/reference)/(b/reference) = a/b := by
  have b0 := Rat.ne_of_gt hb
  have r0 := Rat.ne_of_gt hr
  have ha := Rat.div_mul_cancel (a := a) r0
  have hbr := Rat.div_mul_cancel (a := b) r0
  have br0 : b/reference ≠ 0 := by intro h; rw [h] at hbr; grind
  have h := Rat.div_mul_cancel (a := a/reference) br0
  have h' := Rat.div_mul_cancel (a := a) b0
  grind

theorem two_signed_light_readings (p : Nat) (live : 0 < p) :
    ((p:Rat)-0)/(p+0) = 1 ∧ (0-(p:Rat))/(0+p) = -1 := by
  have h : (p:Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt live)
  have := Rat.div_mul_cancel (a := -(p:Rat)) h
  have := Rat.div_mul_cancel (a := (p:Rat)) h
  grind

end Distinguishability
