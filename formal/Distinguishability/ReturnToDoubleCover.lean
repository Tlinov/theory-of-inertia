import Distinguishability.ActiveReturns
import Distinguishability.PhaseDimensionSelection

namespace Distinguishability

/-!
# ReturnToDoubleCover: Honest Two-Sided Bridge from Elementary Exchanges to Double Return

Establishes both sides of the mathematical boundary between the bare permutation dynamics of
`ActiveReturns.lean` and the spinor double-return relations of `Cl_{0,k}`:

1. **Contrast Theorem (`S_n` bare exchanges without sign):**
   In `ActiveReturns.lean`, `exchangedRole site` is the unsigned transposition `(none ↔ some site)`
   on `Option P`. For two distinct sites `a ≠ b`, the composite `exchangedRole b ∘ exchangedRole a`
   does **not** have order 4 or a polarity sign: its square moves `none ↦ some b ≠ none`, and it
   forms an exact **3-cycle of order 3** (`none ↦ some a ↦ some b ↦ none`).

2. **Anticommuting-Involution Bridge (`R_i^2 = +1` + explicit `R_i R_j = -R_j R_i`):**
   Adding the **independent algebraic condition** of sign reversal upon swapping two distinct
   involutions (`R_i R_j = -R_j R_i` for `i ≠ j`, strictly stronger than `exchanged_role_involution`
   alone) yields:
   - automatic double return `X_{o,i}^2 = (R_o R_i)^2 = -1` for every carrier–site pair `o ≠ i`;
   - Clifford generator relations `E_idx^2 = -1` and `E_1 E_2 = -E_2 E_1` on `E_idx = R_o R_{site idx}`;
   - cancellation of the shared mediator `o` on 3 participants `{o, a, b}` (`(R_o R_a)(R_o R_b) = -R_a R_b`),
     inducing a genuine multiplicative homomorphism `triangleQ8Map : Q8 → α` from `Q_8`;
   - genuine breakdown of double return on 4 participants `{o, a, b, c}` whenever `neg one ≠ one`:
     because `AB = -R_a R_b` has already cancelled `o`, its support `{a, b}` is disjoint from
     `C = R_o R_c` (`{o, c} ∩ {a, b} = ∅`), forcing `C(AB) = (AB)C` and `(C(AB))^2 = +1 ≠ -1`.
-/

-- ============================================================================
-- 1. Contrast: Bare `exchangedRole` (`S_n`) Forms an Order-3 Cycle, Not Q_8
-- ============================================================================

def twoSiteBareStep [DecidableEq P] (a b : P) (role : Option P) : Option P :=
  exchangedRole b (exchangedRole a role)

theorem bare_exchanged_role_noncommuting [DecidableEq P] {a b : P} (hab : a ≠ b) :
    twoSiteBareStep a b none = some a ∧
    twoSiteBareStep b a none = some b ∧
    twoSiteBareStep a b none ≠ twoSiteBareStep b a none := by
  have hba : b ≠ a := Ne.symm hab
  refine ⟨?_, ?_, ?_⟩
  · simp [twoSiteBareStep, exchangedRole, hab]
  · simp [twoSiteBareStep, exchangedRole, hba]
  · simp [twoSiteBareStep, exchangedRole, hab, hba]

theorem bare_exchanged_role_square_not_id [DecidableEq P] {a b : P} (hab : a ≠ b) :
    twoSiteBareStep a b (twoSiteBareStep a b none) = some b ∧
    twoSiteBareStep a b (twoSiteBareStep a b none) ≠ none := by
  refine ⟨?_, ?_⟩
  · simp [twoSiteBareStep, exchangedRole, hab]
  · simp [twoSiteBareStep, exchangedRole, hab]

theorem bare_exchanged_role_three_cycle [DecidableEq P] {a b : P} (hab : a ≠ b)
    (role : Option P) :
    twoSiteBareStep a b (twoSiteBareStep a b (twoSiteBareStep a b role)) = role := by
  have hba : b ≠ a := Ne.symm hab
  cases role with
  | none =>
    simp [twoSiteBareStep, exchangedRole, hab, hba]
  | some p =>
    by_cases hpa : p = a
    · subst p
      simp [twoSiteBareStep, exchangedRole, hab, hba]
    · by_cases hpb : p = b
      · subst p
        simp [twoSiteBareStep, exchangedRole, hab, hba]
      · simp [twoSiteBareStep, exchangedRole, hpa, hpb]

-- ============================================================================
-- 2. Even-Product Relations from Anticommuting Involutions (`R_i^2 = +1`)
-- ============================================================================

structure AnticommutingInvolutions (P α : Type) extends SignedMonoid α where
  R : P → α
  involution : ∀ i : P, mul (R i) (R i) = one
  anticommute_distinct : ∀ {i j : P}, i ≠ j → mul (R i) (R j) = neg (mul (R j) (R i))

def pairCycle {P α : Type} (S : AnticommutingInvolutions P α) (o i : P) : α :=
  S.mul (S.R o) (S.R i)

theorem pair_cycle_double_return {P α : Type} (S : AnticommutingInvolutions P α)
    {o i : P} (hoi : o ≠ i) :
    S.mul (pairCycle S o i) (pairCycle S o i) = S.neg S.one := by
  unfold pairCycle
  calc
    S.mul (S.mul (S.R o) (S.R i)) (S.mul (S.R o) (S.R i))
      = S.mul (S.R o) (S.mul (S.mul (S.R i) (S.R o)) (S.R i)) := by
          simp only [S.mul_assoc]
    _ = S.mul (S.R o) (S.mul (S.neg (S.mul (S.R o) (S.R i))) (S.R i)) := by
          rw [S.anticommute_distinct (Ne.symm hoi)]
    _ = S.neg (S.mul (S.mul (S.R o) (S.R o)) (S.mul (S.R i) (S.R i))) := by
          rw [S.neg_mul, S.mul_neg]
          simp only [S.mul_assoc]
    _ = S.neg S.one := by
          rw [S.involution o, S.involution i, S.one_mul]

theorem shared_mediator_cancels {P α : Type} (S : AnticommutingInvolutions P α)
    {o a b : P} (hoa : o ≠ a) :
    S.mul (pairCycle S o a) (pairCycle S o b) = S.neg (pairCycle S a b) := by
  unfold pairCycle
  calc
    S.mul (S.mul (S.R o) (S.R a)) (S.mul (S.R o) (S.R b))
      = S.mul (S.R o) (S.mul (S.mul (S.R a) (S.R o)) (S.R b)) := by
          simp only [S.mul_assoc]
    _ = S.mul (S.R o) (S.mul (S.neg (S.mul (S.R o) (S.R a))) (S.R b)) := by
          rw [S.anticommute_distinct (Ne.symm hoa)]
    _ = S.neg (S.mul (S.mul (S.R o) (S.R o)) (S.mul (S.R a) (S.R b))) := by
          rw [S.neg_mul, S.mul_neg]
          simp only [S.mul_assoc]
    _ = S.neg (S.mul (S.R a) (S.R b)) := by
          rw [S.involution o, S.one_mul]

theorem pair_cycles_satisfy_clifford_relations {P α I : Type} (S : AnticommutingInvolutions P α)
    (o : P) (site : I → P)
    (hDistinctFromO : ∀ idx : I, o ≠ site idx)
    (hSiteInj : ∀ idx1 idx2 : I, site idx1 = site idx2 → idx1 = idx2) :
    (∀ idx : I, S.mul (pairCycle S o (site idx)) (pairCycle S o (site idx)) = S.neg S.one) ∧
    (∀ {idx1 idx2 : I}, idx1 ≠ idx2 →
      S.mul (pairCycle S o (site idx1)) (pairCycle S o (site idx2)) =
        S.neg (S.mul (pairCycle S o (site idx2)) (pairCycle S o (site idx1)))) := by
  refine ⟨fun idx => pair_cycle_double_return S (hDistinctFromO idx), ?_⟩
  intro idx1 idx2 hne
  have hSiteNe : site idx1 ≠ site idx2 := fun heq => hne (hSiteInj idx1 idx2 heq)
  rw [shared_mediator_cancels S (hDistinctFromO idx1),
      shared_mediator_cancels S (hDistinctFromO idx2)]
  unfold pairCycle
  rw [S.anticommute_distinct hSiteNe, S.neg_neg]

theorem shared_mediator_triangle_q8 {P α : Type} (S : AnticommutingInvolutions P α)
    {o a b : P} (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b) :
    let A := pairCycle S o a
    let B := pairCycle S o b
    S.mul A A = S.neg S.one ∧
    S.mul B B = S.neg S.one ∧
    S.mul (S.mul A B) (S.mul A B) = S.neg S.one ∧
    S.mul B A = S.neg (S.mul A B) := by
  intro A B
  have hA : S.mul A A = S.neg S.one := pair_cycle_double_return S hoa
  have hB : S.mul B B = S.neg S.one := pair_cycle_double_return S hob
  have hAB_eq : S.mul A B = S.neg (pairCycle S a b) := shared_mediator_cancels S hoa
  have hAB_sq : S.mul (S.mul A B) (S.mul A B) = S.neg S.one := by
    rw [hAB_eq, S.neg_mul, S.mul_neg, S.neg_neg]
    exact pair_cycle_double_return S hab
  have hAnti : S.mul B A = S.neg (S.mul A B) :=
    anticommute_of_double_return S.toSignedMonoid A B hA hB hAB_sq
  exact ⟨hA, hB, hAB_sq, hAnti⟩

def triangleQ8Core {P α : Type} (S : AnticommutingInvolutions P α) (o a b : P)
    (x y : Bool) : α :=
  let A := pairCycle S o a
  let B := pairCycle S o b
  match x, y with
  | false, false => S.one
  | true,  false => A
  | false, true  => B
  | true,  true  => S.mul A B

def triangleQ8Map {P α : Type} (S : AnticommutingInvolutions P α) (o a b : P) (q : Q8) : α :=
  let (s, x, y) := q
  if s then S.neg (triangleQ8Core S o a b x y) else triangleQ8Core S o a b x y

theorem triangle_q8_homomorphism {P α : Type} (S : AnticommutingInvolutions P α)
    {o a b : P} (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b) (u v : Q8) :
    triangleQ8Map S o a b (false, false, false) = S.one ∧
    triangleQ8Map S o a b (q8Mul u v) =
      S.mul (triangleQ8Map S o a b u) (triangleQ8Map S o a b v) := by
  refine ⟨rfl, ?_⟩
  rcases shared_mediator_triangle_q8 S hoa hob hab with ⟨hA, hB, hAB_sq, hBA⟩
  have hAB_A : S.mul (S.mul (pairCycle S o a) (pairCycle S o b)) (pairCycle S o a) = pairCycle S o b := by
    calc
      S.mul (S.mul (pairCycle S o a) (pairCycle S o b)) (pairCycle S o a)
        = S.mul (pairCycle S o a) (S.mul (pairCycle S o b) (pairCycle S o a)) := by rw [S.mul_assoc]
      _ = S.neg (S.mul (S.mul (pairCycle S o a) (pairCycle S o a)) (pairCycle S o b)) := by
            rw [hBA, S.mul_neg, ← S.mul_assoc]
      _ = pairCycle S o b := by rw [hA, S.neg_mul, S.one_mul, S.neg_neg]
  have hAB_B : S.mul (S.mul (pairCycle S o a) (pairCycle S o b)) (pairCycle S o b) =
      S.neg (pairCycle S o a) := by
    calc
      S.mul (S.mul (pairCycle S o a) (pairCycle S o b)) (pairCycle S o b)
        = S.mul (pairCycle S o a) (S.mul (pairCycle S o b) (pairCycle S o b)) := by rw [S.mul_assoc]
      _ = S.neg (pairCycle S o a) := by rw [hB, S.mul_neg, S.mul_one]
  have hA_AB : S.mul (pairCycle S o a) (S.mul (pairCycle S o a) (pairCycle S o b)) =
      S.neg (pairCycle S o b) := by
    calc
      S.mul (pairCycle S o a) (S.mul (pairCycle S o a) (pairCycle S o b))
        = S.mul (S.mul (pairCycle S o a) (pairCycle S o a)) (pairCycle S o b) := by rw [← S.mul_assoc]
      _ = S.neg (pairCycle S o b) := by rw [hA, S.neg_mul, S.one_mul]
  have hB_AB : S.mul (pairCycle S o b) (S.mul (pairCycle S o a) (pairCycle S o b)) =
      pairCycle S o a := by
    calc
      S.mul (pairCycle S o b) (S.mul (pairCycle S o a) (pairCycle S o b))
        = S.mul (S.mul (pairCycle S o b) (pairCycle S o a)) (pairCycle S o b) := by rw [← S.mul_assoc]
      _ = S.neg (S.mul (pairCycle S o a) (S.mul (pairCycle S o b) (pairCycle S o b))) := by
            rw [hBA, S.neg_mul, S.mul_assoc]
      _ = pairCycle S o a := by rw [hB, S.mul_neg, S.mul_one, S.neg_neg]
  rcases u with ⟨su, xu, yu⟩
  rcases v with ⟨sv, xv, yv⟩
  have hCore :
      S.mul (triangleQ8Core S o a b xu yu) (triangleQ8Core S o a b xv yv) =
        if xor (xor (xu && xv) (yu && yv)) (yu && xv) then
          S.neg (triangleQ8Core S o a b (xor xu xv) (xor yu yv))
        else
          triangleQ8Core S o a b (xor xu xv) (xor yu yv) := by
    cases xu <;> cases yu <;> cases xv <;> cases yv <;>
      dsimp [triangleQ8Core] <;>
      first
      | exact S.one_mul _
      | exact S.mul_one _
      | exact hA
      | rfl
      | exact hA_AB
      | exact hBA
      | exact hB
      | exact hB_AB
      | exact hAB_A
      | exact hAB_B
      | exact hAB_sq
  let c := xor (xor (xu && xv) (yu && yv)) (yu && xv)
  have hCoreC :
      S.mul (triangleQ8Core S o a b xu yu) (triangleQ8Core S o a b xv yv) =
        if c then S.neg (triangleQ8Core S o a b (xor xu xv) (xor yu yv))
        else triangleQ8Core S o a b (xor xu xv) (xor yu yv) := hCore
  change (if xor (xor (xor (xor su sv) (xu && xv)) (yu && yv)) (yu && xv) then
            S.neg (triangleQ8Core S o a b (xor xu xv) (xor yu yv))
          else
            triangleQ8Core S o a b (xor xu xv) (xor yu yv)) =
         S.mul (if su then S.neg (triangleQ8Core S o a b xu yu) else triangleQ8Core S o a b xu yu)
               (if sv then S.neg (triangleQ8Core S o a b xv yv) else triangleQ8Core S o a b xv yv)
  have hLhs : xor (xor (xor (xor su sv) (xu && xv)) (yu && yv)) (yu && xv) = xor (xor su sv) c := by
    dsimp [c]; cases su <;> cases sv <;> cases (xu && xv) <;> cases (yu && yv) <;> cases (yu && xv) <;> rfl
  rw [hLhs]
  revert hCoreC
  generalize c = cb
  intro hCoreC
  cases su <;> cases sv <;> cases cb
  · dsimp at hCoreC ⊢; exact hCoreC.symm
  · dsimp at hCoreC ⊢; exact hCoreC.symm
  · dsimp at hCoreC ⊢; rw [S.mul_neg, hCoreC]
  · dsimp at hCoreC ⊢; rw [S.mul_neg, hCoreC, S.neg_neg]
  · dsimp at hCoreC ⊢; rw [S.neg_mul, hCoreC]
  · dsimp at hCoreC ⊢; rw [S.neg_mul, hCoreC, S.neg_neg]
  · dsimp at hCoreC ⊢; rw [S.neg_mul, S.mul_neg, S.neg_neg, hCoreC]
  · dsimp at hCoreC ⊢; rw [S.neg_mul, S.mul_neg, S.neg_neg, hCoreC]

theorem disjoint_pair_cycles_commute {P α : Type} (S : AnticommutingInvolutions P α)
    {p q r s : P} (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) :
    S.mul (pairCycle S p q) (pairCycle S r s) = S.mul (pairCycle S r s) (pairCycle S p q) := by
  unfold pairCycle
  have step1 : S.mul (S.R q) (S.mul (S.R r) (S.R s)) = S.mul (S.mul (S.R r) (S.R s)) (S.R q) := by
    calc
      S.mul (S.R q) (S.mul (S.R r) (S.R s))
        = S.mul (S.mul (S.R q) (S.R r)) (S.R s) := by rw [← S.mul_assoc]
      _ = S.neg (S.mul (S.R r) (S.mul (S.R q) (S.R s))) := by
            rw [S.anticommute_distinct hqr, S.neg_mul, S.mul_assoc]
      _ = S.neg (S.neg (S.mul (S.R r) (S.mul (S.R s) (S.R q)))) := by
            rw [S.anticommute_distinct hqs, S.mul_neg]
      _ = S.mul (S.mul (S.R r) (S.R s)) (S.R q) := by rw [S.neg_neg, S.mul_assoc]
  have step2 : S.mul (S.R p) (S.mul (S.R r) (S.R s)) = S.mul (S.mul (S.R r) (S.R s)) (S.R p) := by
    calc
      S.mul (S.R p) (S.mul (S.R r) (S.R s))
        = S.mul (S.mul (S.R p) (S.R r)) (S.R s) := by rw [← S.mul_assoc]
      _ = S.neg (S.mul (S.R r) (S.mul (S.R p) (S.R s))) := by
            rw [S.anticommute_distinct hpr, S.neg_mul, S.mul_assoc]
      _ = S.neg (S.neg (S.mul (S.R r) (S.mul (S.R s) (S.R p)))) := by
            rw [S.anticommute_distinct hps, S.mul_neg]
      _ = S.mul (S.mul (S.R r) (S.R s)) (S.R p) := by rw [S.neg_neg, S.mul_assoc]
  calc
    S.mul (S.mul (S.R p) (S.R q)) (S.mul (S.R r) (S.R s))
      = S.mul (S.R p) (S.mul (S.R q) (S.mul (S.R r) (S.R s))) := by rw [S.mul_assoc]
    _ = S.mul (S.R p) (S.mul (S.mul (S.R r) (S.R s)) (S.R q)) := by rw [step1]
    _ = S.mul (S.mul (S.R p) (S.mul (S.R r) (S.R s))) (S.R q) := by rw [← S.mul_assoc]
    _ = S.mul (S.mul (S.mul (S.R r) (S.R s)) (S.R p)) (S.R q) := by rw [step2]
    _ = S.mul (S.mul (S.R r) (S.R s)) (S.mul (S.R p) (S.R q)) := by rw [S.mul_assoc]

theorem fourth_site_disjoint_pair_breaks_double_return {P α : Type}
    (S : AnticommutingInvolutions P α)
    (hSign : S.neg S.one ≠ S.one)
    {o a b c : P}
    (hoa : o ≠ a) (hob : o ≠ b) (hoc : o ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let A := pairCycle S o a
    let B := pairCycle S o b
    let C := pairCycle S o c
    let CAB := S.mul C (S.mul A B)
    S.mul (S.mul A B) (S.mul A B) = S.neg S.one ∧
    S.mul (S.mul A C) (S.mul A C) = S.neg S.one ∧
    S.mul (S.mul B C) (S.mul B C) = S.neg S.one ∧
    S.mul C (S.mul A B) = S.mul (S.mul A B) C ∧
    S.mul CAB CAB = S.one ∧
    S.mul CAB CAB ≠ S.neg S.one := by
  intro A B C CAB
  have triAB := shared_mediator_triangle_q8 S hoa hob hab
  have triAC := shared_mediator_triangle_q8 S hoa hoc hac
  have triBC := shared_mediator_triangle_q8 S hob hoc hbc
  have hAB_eq : S.mul A B = S.neg (pairCycle S a b) := shared_mediator_cancels S hoa
  have hDisjComm : S.mul C (pairCycle S a b) = S.mul (pairCycle S a b) C :=
    disjoint_pair_cycles_commute S hoa hob (Ne.symm hac) (Ne.symm hbc)
  have hComm : S.mul C (S.mul A B) = S.mul (S.mul A B) C := by
    rw [hAB_eq, S.mul_neg, S.neg_mul, hDisjComm]
  have hSqOne : S.mul CAB CAB = S.one := by
    dsimp [CAB]
    calc
      S.mul (S.mul C (S.mul A B)) (S.mul C (S.mul A B))
        = S.mul C (S.mul (S.mul (S.mul A B) C) (S.mul A B)) := by simp only [S.mul_assoc]
      _ = S.mul C (S.mul (S.mul C (S.mul A B)) (S.mul A B)) := by rw [← hComm]
      _ = S.mul (S.mul C C) (S.mul (S.mul A B) (S.mul A B)) := by simp only [S.mul_assoc]
      _ = S.mul (S.neg S.one) (S.neg S.one) := by
            rw [pair_cycle_double_return S hoc, triAB.2.2.1]
      _ = S.one := by rw [S.neg_mul, S.mul_neg, S.neg_neg, S.one_mul]
  have hNotNegOne : S.mul CAB CAB ≠ S.neg S.one := by
    rw [hSqOne]
    exact fun h => hSign h.symm
  exact ⟨triAB.2.2.1, triAC.2.2.1, triBC.2.2.1, hComm, hSqOne, hNotNegOne⟩

end Distinguishability
