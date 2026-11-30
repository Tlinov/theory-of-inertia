import Std

namespace Composition

theorem bucket_elimination (dependent : Bool → S → Prop) (rest : S → Prop) (s : S) :
    (∃ x, dependent x s ∧ rest s) ↔
    ((dependent false s ∨ dependent true s) ∧ rest s) := by
  constructor
  · rintro ⟨x, h, unchanged⟩
    cases x with
    | false => exact ⟨Or.inl h, unchanged⟩
    | true => exact ⟨Or.inr h, unchanged⟩
  · rintro ⟨h, unchanged⟩
    rcases h with h | h
    · exact ⟨false, h, unchanged⟩
    · exact ⟨true, h, unchanged⟩

theorem choice_correct (lo hi : Bool) (existsChoice : (lo || hi) = true) :
    (if (hi && !lo) then hi else lo) = true := by
  cases lo <;> cases hi <;> simp_all

def ExactProjection (f : A → Prop) (g : B → Prop) (binding : A → B) : Prop :=
  ∀ b, g b ↔ ∃ a, f a ∧ binding a = b

theorem projection_composes (f : A → Prop) (g : B → Prop) (h : C → Prop)
    (p : A → B) (q : B → C)
    (first : ExactProjection f g p) (second : ExactProjection g h q) :
    ExactProjection f h (fun a => q (p a)) := by
  intro c
  constructor
  · intro hc
    obtain ⟨b, gb, qb⟩ := (second c).mp hc
    obtain ⟨a, fa, pa⟩ := (first b).mp gb
    exact ⟨a, fa, by simpa only [pa] using qb⟩
  · rintro ⟨a, fa, qa⟩
    apply (second c).mpr
    exact ⟨p a, (first (p a)).mpr ⟨a, fa, rfl⟩, qa⟩

theorem witness_composes (f : A → Prop) (g : B → Prop) (h : C → Prop)
    (p : A → B) (q : B → C) (restoreFirst : B → A) (restoreSecond : C → B)
    (first : ∀ b, g b → f (restoreFirst b) ∧ p (restoreFirst b) = b)
    (second : ∀ c, h c → g (restoreSecond c) ∧ q (restoreSecond c) = c) :
    ∀ c, h c → f (restoreFirst (restoreSecond c)) ∧
      q (p (restoreFirst (restoreSecond c))) = c := by
  intro c hc
  obtain ⟨gb, qb⟩ := second c hc
  obtain ⟨fa, pa⟩ := first (restoreSecond c) gb
  exact ⟨fa, by simpa only [pa] using qb⟩

theorem xor_pivot (a r : Bool) : Bool.xor (Bool.xor a r) a = r := by
  cases a <;> cases r <;> decide

theorem xor_inverse (v a r : Bool) (equation : Bool.xor v a = r) :
    v = Bool.xor a r := by
  cases v <;> cases a <;> cases r <;> simp_all

theorem xor_substitute (a b r t : Bool) :
    Bool.xor (Bool.xor a r) b = t ↔ Bool.xor a b = Bool.xor r t := by
  cases a <;> cases b <;> cases r <;> cases t <;> decide

theorem xor_bucket (a r : Bool) (b t : I → Bool) :
    (∃ v, Bool.xor v a = r ∧ ∀ i, Bool.xor v (b i) = t i) ↔
    (∀ i, Bool.xor a (b i) = Bool.xor r (t i)) := by
  constructor
  · rintro ⟨v, pivot, others⟩ i
    have same := xor_inverse v a r pivot
    exact (xor_substitute a (b i) r (t i)).mp (by simpa only [same] using others i)
  · intro compatible
    refine ⟨Bool.xor a r, xor_pivot a r, ?_⟩
    intro i
    exact (xor_substitute a (b i) r (t i)).mpr (compatible i)

def nae (a b c : Bool) : Prop := ¬ (a = b ∧ b = c)

/- Any five Boolean values contain a monochromatic triple. This supplies
   the expected UNSAT result for complete-NAE benchmarks of every size >= 5. -/
theorem nae_five (a b c d e : Bool) :
    ¬ (nae a b c ∧ nae a b d ∧ nae a b e ∧ nae a c d ∧ nae a c e ∧
       nae a d e ∧ nae b c d ∧ nae b c e ∧ nae b d e ∧ nae c d e) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp [nae]

#print axioms bucket_elimination
#print axioms choice_correct
#print axioms projection_composes
#print axioms witness_composes
#print axioms xor_bucket
#print axioms nae_five
end Composition
