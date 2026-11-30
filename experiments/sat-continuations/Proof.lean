import Std

/- This file proves semantic lemmas for the experiment. It does not claim to
   verify Python, a polynomial SAT algorithm, or P versus NP. -/
namespace SatContinuations

def set (a : Nat → Bool) (slot : Nat) (value : Bool) : Nat → Bool :=
  fun i => if i = slot then value else a i

theorem set_current (a : Nat → Bool) (slot : Nat) :
    set a slot (a slot) = a := by
  funext i
  by_cases h : i = slot
  · simp [set, h]
  · simp [set, h]

def Satisfiable (formula : (Nat → Bool) → Prop) := ∃ a, formula a

def cofactor (formula : (Nat → Bool) → Prop) (slot : Nat) (value : Bool) :=
  fun a => formula (set a slot value)

theorem shannon_complete (formula : (Nat → Bool) → Prop) (slot : Nat) :
    Satisfiable formula ↔
      Satisfiable (cofactor formula slot false) ∨
      Satisfiable (cofactor formula slot true) := by
  constructor
  · intro ⟨a, holds⟩
    have same := set_current a slot
    cases h : a slot with
    | false =>
      left
      refine ⟨a, ?_⟩
      change formula (set a slot false)
      rw [h] at same
      simpa only [same] using holds
    | true =>
      right
      refine ⟨a, ?_⟩
      change formula (set a slot true)
      rw [h] at same
      simpa only [same] using holds
  · intro h
    rcases h with ⟨a, holds⟩ | ⟨a, holds⟩
    · exact ⟨set a slot false, holds⟩
    · exact ⟨set a slot true, holds⟩

/- For F(x,y) = conjunction_i (x_i = y_i), setting x=a leaves exactly y=a.
   Thus every distinct past has a distinct future Boolean function. -/
def equalityResidual (past future : Fin n → Bool) : Prop := past = future

theorem distinct_future {a b : Fin n → Bool} (different : a ≠ b) :
    ∃ future, equalityResidual a future ∧ ¬ equalityResidual b future := by
  refine ⟨a, rfl, ?_⟩
  intro same
  exact different same.symm

theorem exact_encoding_injective (encode : (Fin n → Bool) → Q)
    (decode : Q → (Fin n → Bool) → Prop)
    (correct : ∀ a future, decode (encode a) future ↔ equalityResidual a future) :
    ∀ a b, encode a = encode b → a = b := by
  intro a b same
  have accepts : decode (encode a) a := (correct a a).mpr rfl
  rw [same] at accepts
  exact ((correct b a).mp accepts).symm

/- Distinct states can share one parameterized law with separate bindings. -/
def boundForm (binding future : Fin n → Bool) : Prop :=
  ∀ i, binding i = future i

theorem parameterized_form_exact (a future : Fin n → Bool) :
    boundForm a future ↔ equalityResidual a future := by
  constructor
  · exact fun h => funext h
  · intro h i
    exact congrFun h i

/- Conjunction factors only when each component has its own slot domain. -/
theorem independent_components (left : (A → Bool) → Prop) (right : (B → Bool) → Prop) :
    (∃ state : Sum A B → Bool,
      left (fun a => state (.inl a)) ∧ right (fun b => state (.inr b))) ↔
    (∃ a, left a) ∧ (∃ b, right b) := by
  constructor
  · intro ⟨state, l, r⟩
    exact ⟨⟨fun a => state (.inl a), l⟩, ⟨fun b => state (.inr b), r⟩⟩
  · intro ⟨⟨a, l⟩, ⟨b, r⟩⟩
    exact ⟨Sum.elim a b, l, r⟩

/- Strict 3-CNF padding preserves equality for every value of the auxiliary z. -/
def pair3 (x y z : Bool) : Bool :=
  ((!x || y || z) && (!x || y || !z)) &&
  ((x || !y || z) && (x || !y || !z))

theorem strict_three_equality (x y z : Bool) : pair3 x y z = (x == y) := by
  cases x <;> cases y <;> cases z <;> decide

/- Row addition over GF(2) preserves constraints when the source row is kept. -/
theorem xor_row_operation (x y a b : Bool) :
    (x = a ∧ y = b) ↔ (x = a ∧ Bool.xor x y = Bool.xor a b) := by
  cases x <;> cases y <;> cases a <;> cases b <;> decide

theorem odd_zero_contradiction : ¬ (false = true) := by decide

#print axioms shannon_complete
#print axioms distinct_future
#print axioms exact_encoding_injective
#print axioms parameterized_form_exact
#print axioms independent_components
#print axioms strict_three_equality
#print axioms xor_row_operation

end SatContinuations
