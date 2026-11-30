import Std

namespace Cardinality

/- The forbidden all-equal k-subset exists exactly when that value occurs
   at least k times. Sublist keeps the multiplicity of selected positions. -/
theorem complete_family_bound (xs : List Bool) (value : Bool) (k : Nat) :
    (¬ (List.replicate k value).Sublist xs) ↔ xs.count value < k := by
  rw [List.replicate_sublist_iff]
  omega

theorem count_partition (xs : List Bool) :
    xs.count false + xs.count true = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases x <;> simp_all <;> omega

theorem positive_family_lower (xs : List Bool) (k : Nat) :
    (¬ (List.replicate k false).Sublist xs) ↔ xs.length < xs.count true + k := by
  rw [complete_family_bound]
  have partition := count_partition xs
  omega

theorem two_capacity_conflict (xs : List Bool) (k : Nat)
    (noZero : ¬ (List.replicate k false).Sublist xs)
    (noOne : ¬ (List.replicate k true).Sublist xs)
    (tooMany : 2 * k ≤ xs.length + 1) : False := by
  have zeros := (complete_family_bound xs false k).mp noZero
  have ones := (complete_family_bound xs true k).mp noOne
  have partition := count_partition xs
  omega

/- Exact projection of any predicate of a count; no truth table over vectors. -/
theorem count_projection (allowed : Nat → Prop) (t : Nat) :
    (∃ bit : Bool, allowed (t + if bit then 1 else 0)) ↔
    (allowed t ∨ allowed (t + 1)) := by
  constructor
  · rintro ⟨bit, holds⟩
    cases bit with
    | false => exact Or.inl (by simpa using holds)
    | true => exact Or.inr (by simpa using holds)
  · intro h
    rcases h with h | h
    · exact ⟨false, by simpa using h⟩
    · exact ⟨true, by simpa using h⟩

theorem profile_intersection (p q : Nat → Prop) (t : Nat) :
    (fun n => p n ∧ q n) t ↔ p t ∧ q t := Iff.rfl

theorem interval_projection (lower upper t : Nat) (nonempty : lower ≤ upper) :
    ((lower ≤ t ∧ t ≤ upper) ∨ (lower ≤ t+1 ∧ t+1 ≤ upper)) ↔
    (lower ≤ t+1 ∧ t ≤ upper) := by omega

theorem profile_choice (allowed : Nat → Bool) (t : Nat)
    (existsChoice : (allowed t || allowed (t+1)) = true) :
    allowed (t + if allowed (t+1) && !allowed t then 1 else 0) = true := by
  cases h0 : allowed t <;> cases h1 : allowed (t+1) <;> simp_all

#print axioms complete_family_bound
#print axioms count_partition
#print axioms positive_family_lower
#print axioms two_capacity_conflict
#print axioms count_projection
#print axioms interval_projection
#print axioms profile_choice
end Cardinality
