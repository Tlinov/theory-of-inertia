import Std

namespace Overlap

def bit (x : Bool) : Nat := if x then 1 else 0

/- All relations observe one shared choice at the interface. -/
theorem shared_projection (f : Bool → Prop) :
    (∃ x, f x) ↔ f false ∨ f true := by
  constructor
  · rintro ⟨x, h⟩
    cases x with
    | false => exact Or.inl h
    | true => exact Or.inr h
  · rintro (h | h)
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩

theorem partial_overlap (p q : Nat → Prop) (a i b : Nat) :
    (∃ x : Bool, p (a+i+bit x) ∧ q (b+i+bit x)) ↔
    ((p (a+i) ∧ q (b+i)) ∨ (p (a+i+1) ∧ q (b+i+1))) := by
  rw [shared_projection]
  simp [bit]

theorem reconstruct_choice (f : Bool → Bool)
    (accepted : (f false || f true) = true) :
    f (f true && !f false) = true := by
  cases h0 : f false <;> cases h1 : f true <;> simp_all

/- A later constraint can distinguish individual owners inside any block. -/
theorem preserves_every_continuation {S : Type} (f : Bool → S → Prop)
    (profile : S → Prop) (exact : ∀ s, profile s ↔ ∃ x, f x s)
    (continuation : S → Prop) (s : S) :
    (∃ x, f x s ∧ continuation s) ↔ profile s ∧ continuation s := by
  constructor
  · rintro ⟨x, h, c⟩
    exact ⟨(exact s).mpr ⟨x, h⟩, c⟩
  · rintro ⟨h, c⟩
    rcases (exact s).mp h with ⟨x, hx⟩
    exact ⟨x, hx, c⟩

theorem refinement_adds_counts (left right : List Bool) :
    (left ++ right).count true = left.count true + right.count true := by simp

/- Keep the relation readers themselves; no enumeration of the boundary type
   is assumed. Each one reads the same bit at the shared intersection. -/
def joint {S : Type} (readers : List (Bool → S → Bool)) (x : Bool) (s : S) : Bool :=
  readers.all (fun read => read x s)

def throat {S : Type} (readers : List (Bool → S → Bool)) (s : S) : Bool :=
  joint readers false s || joint readers true s

theorem factorized_throat_exact {S : Type} (readers : List (Bool → S → Bool)) (s : S) :
    throat readers s = true ↔ ∃ x, ∀ read ∈ readers, read x s = true := by
  rw [shared_projection]
  simp [throat, joint, List.all_eq_true]

theorem factorized_throat_witness {S : Type} (readers : List (Bool → S → Bool)) (s : S)
    (accepted : throat readers s = true) :
    joint readers (joint readers true s && !joint readers false s) s = true :=
  reconstruct_choice (fun x => joint readers x s) accepted

/- A conjunctive branch implied by its neighbor is absorbed without opening
   either boundary into a table. Witness reconstruction still uses both. -/
theorem absorbed_cofactor (low high : Bool) (weaker : low = true → high = true) :
    (low || high) = high := by
  cases low <;> cases high <;> simp_all

theorem joint_cofactor_implication {S : Type} (readers : List (Bool → S → Bool)) (s : S)
    (each : ∀ read ∈ readers, read false s = true → read true s = true) :
    joint readers false s = true → joint readers true s = true := by
  simp only [joint, List.all_eq_true]
  intro accepted read member
  exact each read member (accepted read member)

theorem increasing_throat_absorption {S : Type} (readers : List (Bool → S → Bool)) (s : S)
    (each : ∀ read ∈ readers, read false s = true → read true s = true) :
    throat readers s = joint readers true s :=
  absorbed_cofactor _ _ (joint_cofactor_implication readers s each)

theorem count_observation_sufficient {S : Type}
    (readers : List (Bool → S → Bool)) (s t : S)
    (same : ∀ x read, read ∈ readers → read x s = read x t) :
    throat readers s = throat readers t := by
  have each : ∀ x, joint readers x s = joint readers x t := by
    intro x
    have mapped : readers.map (fun read => read x s) = readers.map (fun read => read x t) := by
      apply List.map_congr_left
      intro read member
      exact same x read member
    have agreed := congrArg (fun bits : List Bool => bits.all id) mapped
    simpa [joint, List.all_map, Function.comp_def] using agreed
  unfold throat
  rw [each false, each true]

/- Choose by the Pascal recurrence; select enumerates position subsets.
   Repeated Boolean values retain their multiplicities in the outer list. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => binom n k + binom n (k+1)

def select {α : Type} : List α → Nat → List (List α)
  | _, 0 => [[]]
  | [], _+1 => []
  | a::xs, k+1 => (select xs k).map (a :: ·) ++ select xs (k+1)

theorem count_bad_subsets (xs : List Bool) (k : Nat) :
    (select xs k).countP (fun ys => ys.all id) = binom (xs.count true) k := by
  induction xs generalizing k with
  | nil => cases k <;> simp [select, binom]
  | cons x xs ih =>
    cases k with
    | zero => simp [select, binom]
    | succ k => cases x <;> simp [select, binom, List.countP_map, Function.comp_def, ih]

/- The certificate partitions the full family into retained clauses and holes.
   A clause is violated exactly when all its selected "bad" bits are true. -/
theorem defects_exact (xs : List Bool) (k : Nat)
    (present missing : List (List Bool))
    (partition : (select xs k).Perm (present ++ missing)) :
    (∀ ys ∈ present, ¬ ys.all id) ↔
      binom (xs.count true) k = missing.countP (fun ys => ys.all id) := by
  have counts := partition.countP_eq (fun ys => ys.all id)
  rw [count_bad_subsets, List.countP_append] at counts
  rw [← List.countP_eq_zero]
  omega

#print axioms shared_projection
#print axioms partial_overlap
#print axioms reconstruct_choice
#print axioms preserves_every_continuation
#print axioms refinement_adds_counts
#print axioms factorized_throat_exact
#print axioms factorized_throat_witness
#print axioms absorbed_cofactor
#print axioms joint_cofactor_implication
#print axioms increasing_throat_absorption
#print axioms count_observation_sufficient
#print axioms count_bad_subsets
#print axioms defects_exact
end Overlap
