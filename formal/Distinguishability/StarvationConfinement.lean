import Distinguishability.UniversalSpinorVolume

namespace Distinguishability

/-!
# StarvationConfinement: Path-Algebra Nilpotents and Dynamical Confinement Under Sustenance Horizon

Formalizes the dynamical confinement law bridging CAR nilpotent transitions (`f^2 = 0`) and
`намерение.txt:76` ("participants unable to close alone mutually reproduce the conditions of each
other's continuation"):

1. **Universal `N`-Cell Path & Matrix-Unit Algebra (`∀ N ∈ ℕ`):**
   - Path composition `(i, j) · (k, l) = δ_{jk} (i, l)` is associative on `Option (Fin N × Fin N)`;
   - Every off-diagonal transition `i ≠ j` is strictly nilpotent (`E_{ij}^2 = 0`, Pauli exclusion);
   - Every reciprocal pair `E_{ij} - E_{ji}` (`i ≠ j`) on `IntMat N` satisfies collective double
     return `(E_{ij} - E_{ji})^2 = -(E_{ii} + E_{jj})` while `E_{ij} E_{ji} + E_{ji} E_{ij} = E_{ii} + E_{jj}`.

2. **Unified Debt-Tracking Sustenance Law (`unifiedIter` on `Fin N`, `∀ N, H_max ∈ ℕ`):**
   A **single** computable multi-tick network law (`UnifiedNetState N`) governs both extinction and
   mutual survival with zero special-case branching:
   - `fuel w = 0` is **strictly absorbing** (dead cells can neither fire transitions nor be revived);
   - a live transition `u → v` (`u ≠ v`, `0 < fuel u`, `0 < fuel v`) opens a pairwise return debt
     `openDebt u v = true` unless it is closing an already-open reciprocal debt `openDebt v u = true`;
   - when a live reciprocal transition `v → u` closes `openDebt u v = true`, both endpoints `u, v`
     renew their sustenance to `H_max`, and `openDebt u v` clears to `false` whenever no fresh
     `u → v` transition simultaneously fires on the same tick (note: pairwise `openDebt` recognizes
     2-cell dimer returns `u ↔ v`; longer `k`-cycles `k ≥ 3` require higher-order path state).
   Under this **exact same** `unifiedIter`:
   - **Extinction of Acyclic / DAG Propagation (`unified_dag_extinct_at_horizon`):** for any `N`, any
     time-dependent schedule `fires t` strictly increasing a rank `rk : Fin N → Nat`, and any initial
     state `initFuel w ≤ H_max`, **zero** cycles ever close and **every** cell reaches `fuel = 0` at
     `t ≥ H_max` (while a unit-speed outward packet `openEscapeIter` has exact trajectory
     `(min t H_max, H_max - t)`, confined within `≤ H_max` steps).
   - **Eternal Survival vs Sharp Threshold of Reciprocal Dimers (`N = 2`):** under alternating hops
     `0 → 1` (`t` even) and `1 → 0` (`t` odd) on the **same** `unifiedIter`, both cells stay strictly
     alive forever (`0 < fuel 0 ∧ 0 < fuel 1`, `∀ t ∈ ℕ`) for **every** `H_max ≥ 2`
     (`unified_dimer_eternal_survival`), whereas at `H_max = 1` absorbing zero extinguishes both cells
     at `t = 1` (`unified_dimer_dies_at_horizon_one`).
-/

-- ============================================================================
-- 1. Universal `N`-Cell Path & Integer Matrix-Unit Algebra (`∀ N ∈ ℕ`)
-- ============================================================================

def pathUnitMul {N : Nat} (x y : Option (Fin N × Fin N)) : Option (Fin N × Fin N) :=
  match x, y with
  | some (i, j), some (k, l) => if j = k then some (i, l) else none
  | _, _ => none

theorem path_unit_mul_assoc {N : Nat} (x y z : Option (Fin N × Fin N)) :
    pathUnitMul (pathUnitMul x y) z = pathUnitMul x (pathUnitMul y z) := by
  cases x with
  | none => rfl
  | some ij =>
    rcases ij with ⟨i, j⟩
    cases y with
    | none => rfl
    | some kl =>
      rcases kl with ⟨k, l⟩
      cases z with
      | none =>
        by_cases hjk : j = k <;> simp [pathUnitMul, hjk]
      | some mn =>
        rcases mn with ⟨m, n⟩
        dsimp [pathUnitMul]
        by_cases hjk : j = k <;> by_cases hlm : l = m <;> simp [hjk, hlm]

theorem off_diagonal_path_nilpotent {N : Nat} {i j : Fin N} (hij : i ≠ j) :
    pathUnitMul (some (i, j)) (some (i, j)) = none := by
  have hji : j ≠ i := Ne.symm hij
  simp [pathUnitMul, hji]

theorem reciprocal_path_restores_cell {N : Nat} (i j : Fin N) :
    pathUnitMul (some (i, j)) (some (j, i)) = some (i, i) ∧
    pathUnitMul (some (i, i)) (some (i, i)) = some (i, i) := by
  simp [pathUnitMul]

abbrev IntMat (N : Nat) := Fin N → Fin N → Int

def matZero (N : Nat) : IntMat N := fun _ _ => 0

def matAdd {N : Nat} (A B : IntMat N) : IntMat N := fun r c => A r c + B r c

def matSub {N : Nat} (A B : IntMat N) : IntMat N := fun r c => A r c - B r c

def matNeg {N : Nat} (A : IntMat N) : IntMat N := fun r c => - A r c

def matUnit {N : Nat} (i j : Fin N) : IntMat N :=
  fun r c => if r = i ∧ c = j then 1 else 0

def matMul {N : Nat} (A B : IntMat N) : IntMat N :=
  fun r c => sumFin (fun k : Fin N => A r k * B k c)

theorem sumFin_neg : ∀ {M : Nat} (u : Fin M → Int),
    sumFin (fun k => - u k) = - sumFin u
  | 0, _ => rfl
  | M + 1, u => by
    simp only [sumFin, sumFin_neg (fun idx : Fin M => u ⟨idx.val + 1, Nat.succ_lt_succ idx.isLt⟩)]
    omega

theorem matUnit_mul {N : Nat} (i j k l : Fin N) :
    matMul (matUnit i j) (matUnit k l) =
      if j = k then matUnit i l else matZero N := by
  by_cases hjk : j = k
  · simp only [hjk, ↓reduceIte]
    funext r c
    dsimp [matMul, matUnit]
    have hfn : (fun m : Fin N =>
        (if r = i ∧ m = k then (1 : Int) else 0) * (if m = k ∧ c = l then 1 else 0)) =
        (fun m : Fin N =>
          if m = k then (if r = i ∧ c = l then 1 else 0) else 0) := by
      funext m
      by_cases hmk : m = k
      · subst m
        by_cases hri : r = i <;> by_cases hcl : c = l <;> simp [hri, hcl]
      · simp [hmk]
    rw [hfn, sumFin_point_mass k]
  · simp only [hjk, ↓reduceIte]
    funext r c
    dsimp [matMul, matUnit, matZero]
    apply sumFin_eq_zero
    intro m
    by_cases hmj : m = j
    · subst m; simp [hjk]
    · simp [hmj]

/-- Universal CAR & collective double-return theorem on `N` cells (`∀ N ∈ ℕ, ∀ i ≠ j`):
    `E_{ij}^2 = 0`, `E_{ji}^2 = 0`, `E_{ij} E_{ji} + E_{ji} E_{ij} = E_{ii} + E_{jj}`, and
    `(E_{ij} - E_{ji})^2 = -(E_{ii} + E_{jj})`. -/
theorem matrix_car_and_collective_double_return {N : Nat} {i j : Fin N} (hij : i ≠ j) :
    let f := matUnit i j
    let fdag := matUnit j i
    matMul f f = matZero N ∧
    matMul fdag fdag = matZero N ∧
    matAdd (matMul f fdag) (matMul fdag f) = matAdd (matUnit i i) (matUnit j j) ∧
    matMul (matSub f fdag) (matSub f fdag) = matNeg (matAdd (matUnit i i) (matUnit j j)) := by
  have hji : j ≠ i := Ne.symm hij
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [matUnit_mul]; simp [hji]
  · rw [matUnit_mul]; simp [hij]
  · rw [matUnit_mul, matUnit_mul]; simp
  · funext r c
    have hexp : matMul (matSub (matUnit i j) (matUnit j i)) (matSub (matUnit i j) (matUnit j i)) r c =
        matMul (matUnit i j) (matUnit i j) r c -
        matMul (matUnit i j) (matUnit j i) r c -
        matMul (matUnit j i) (matUnit i j) r c +
        matMul (matUnit j i) (matUnit j i) r c := by
      dsimp [matMul, matSub]
      have hterm : (fun k : Fin N =>
          (matUnit i j r k - matUnit j i r k) * (matUnit i j k c - matUnit j i k c)) =
          (fun k : Fin N =>
            (matUnit i j r k * matUnit i j k c + matUnit j i r k * matUnit j i k c) +
            (- (matUnit i j r k * matUnit j i k c) + - (matUnit j i r k * matUnit i j k c))) := by
        funext k; grind
      rw [hterm, sumFin_add, sumFin_add, sumFin_add, sumFin_neg, sumFin_neg]
      omega
    rw [hexp, matUnit_mul, matUnit_mul, matUnit_mul, matUnit_mul]
    simp only [hji, hij, ↓reduceIte]
    dsimp [matZero, matNeg, matAdd]
    omega

-- ============================================================================
-- 2. Unified Multi-Tick Debt-Tracking Sustenance Law (`∀ N, H_max ∈ ℕ`)
-- ============================================================================

def anyFin : {N : Nat} → (Fin N → Bool) → Bool
  | 0, _ => false
  | N + 1, p => p ⟨0, Nat.zero_lt_succ N⟩ ||
      anyFin (fun i : Fin N => p ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem anyFin_eq_false : ∀ {N : Nat} (p : Fin N → Bool),
    (∀ i : Fin N, p i = false) → anyFin p = false
  | 0, _, _ => rfl
  | N + 1, p, h => by
    simp only [anyFin, h ⟨0, Nat.zero_lt_succ N⟩, Bool.false_or]
    exact anyFin_eq_false _ (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

structure UnifiedNetState (N : Nat) where
  fuel : Fin N → Nat
  openDebt : Fin N → Fin N → Bool

theorem unifiedNetState_ext {N : Nat} {s1 s2 : UnifiedNetState N}
    (hf : s1.fuel = s2.fuel) (hd : s1.openDebt = s2.openDebt) : s1 = s2 := by
  cases s1; cases s2; simp at hf hd; subst hf; subst hd; rfl

def liveFire {N : Nat} (fires : Fin N → Fin N → Bool) (st : UnifiedNetState N) (u v : Fin N) : Bool :=
  decide (u ≠ v) && fires u v && decide (0 < st.fuel u) && decide (0 < st.fuel v)

def closesCycle {N : Nat} (fires : Fin N → Fin N → Bool) (st : UnifiedNetState N) (w : Fin N) : Bool :=
  anyFin fun v : Fin N =>
    (st.openDebt w v && liveFire fires st v w) ||
    (st.openDebt v w && liveFire fires st w v)

def unifiedStep {N : Nat} (H_max : Nat) (fires : Fin N → Fin N → Bool)
    (st : UnifiedNetState N) : UnifiedNetState N where
  fuel w :=
    if st.fuel w = 0 then 0
    else if closesCycle fires st w then H_max
    else st.fuel w - 1
  openDebt u v :=
    if liveFire fires st u v && !st.openDebt v u then true
    else if st.openDebt u v && liveFire fires st v u then false
    else st.openDebt u v

def unifiedInit {N : Nat} (initFuel : Fin N → Nat) : UnifiedNetState N where
  fuel := initFuel
  openDebt := fun _ _ => false

def unifiedIter {N : Nat} (H_max : Nat) (fires : Nat → Fin N → Fin N → Bool)
    (initFuel : Fin N → Nat) : Nat → UnifiedNetState N
  | 0 => unifiedInit initFuel
  | t + 1 => unifiedStep H_max (fires t) (unifiedIter H_max fires initFuel t)

theorem liveFire_imp_fires {N : Nat} (fires : Fin N → Fin N → Bool)
    (st : UnifiedNetState N) (u v : Fin N)
    (h : liveFire fires st u v = true) : fires u v = true := by
  dsimp [liveFire] at h
  revert h
  cases decide (u ≠ v) <;> cases fires u v <;> simp

theorem unified_dag_debt_strictly_increasing {N : Nat} (H_max : Nat)
    (fires : Nat → Fin N → Fin N → Bool) (rk : Fin N → Nat)
    (hDag : ∀ t u v, fires t u v = true → rk u < rk v)
    (initFuel : Fin N → Nat) :
    ∀ (t : Nat) (u v : Fin N),
      (unifiedIter H_max fires initFuel t).openDebt u v = true → rk u < rk v
  | 0, _, _, h => by simp [unifiedIter, unifiedInit] at h
  | t + 1, u, v, h => by
    let st := unifiedIter H_max fires initFuel t
    change (unifiedStep H_max (fires t) st).openDebt u v = true at h
    dsimp [unifiedStep] at h
    by_cases h1 : (liveFire (fires t) st u v && !st.openDebt v u) = true
    · simp only [Bool.and_eq_true] at h1
      exact hDag t u v (liveFire_imp_fires (fires t) st u v h1.1)
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h2 : (st.openDebt u v && liveFire (fires t) st v u) = true
      · simp [h2] at h
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
        exact unified_dag_debt_strictly_increasing H_max fires rk hDag initFuel t u v h

theorem unified_dag_closes_zero_cycles {N : Nat} (H_max : Nat)
    (fires : Nat → Fin N → Fin N → Bool) (rk : Fin N → Nat)
    (hDag : ∀ t u v, fires t u v = true → rk u < rk v)
    (initFuel : Fin N → Nat) (t : Nat) (w : Fin N) :
    closesCycle (fires t) (unifiedIter H_max fires initFuel t) w = false := by
  let st := unifiedIter H_max fires initFuel t
  apply anyFin_eq_false
  intro v
  cases hA : st.openDebt w v && liveFire (fires t) st v w with
  | true =>
    simp only [Bool.and_eq_true] at hA
    have r1 := unified_dag_debt_strictly_increasing H_max fires rk hDag initFuel t w v hA.1
    have r2 := hDag t v w (liveFire_imp_fires (fires t) st v w hA.2)
    omega
  | false =>
    simp only [Bool.false_or]
    cases hB : st.openDebt v w && liveFire (fires t) st w v with
    | false => rfl
    | true =>
      simp only [Bool.and_eq_true] at hB
      have r1 := unified_dag_debt_strictly_increasing H_max fires rk hDag initFuel t v w hB.1
      have r2 := hDag t w v (liveFire_imp_fires (fires t) st w v hB.2)
      omega

theorem unified_dag_fuel_decay {N : Nat} (H_max : Nat)
    (fires : Nat → Fin N → Fin N → Bool) (rk : Fin N → Nat)
    (hDag : ∀ t u v, fires t u v = true → rk u < rk v)
    (initFuel : Fin N → Nat) (t : Nat) (w : Fin N) :
    (unifiedIter H_max fires initFuel t).fuel w = initFuel w - t := by
  induction t with
  | zero => simp [unifiedIter, unifiedInit]
  | succ t ih =>
    have hNoClose := unified_dag_closes_zero_cycles H_max fires rk hDag initFuel t w
    simp only [unifiedIter, unifiedStep, hNoClose, ih]
    by_cases hz : initFuel w - t = 0 <;> simp [hz] <;> omega

/-- Universal DAG starvation theorem under the unified network law `unifiedIter`:
    if every firing transition strictly increases `rk : Fin N → Nat` and `initFuel w ≤ H_max`,
    every cell reaches `fuel = 0` at `t ≥ H_max`. -/
theorem unified_dag_extinct_at_horizon {N : Nat} (H_max : Nat)
    (fires : Nat → Fin N → Fin N → Bool) (rk : Fin N → Nat)
    (hDag : ∀ t u v, fires t u v = true → rk u < rk v)
    (initFuel : Fin N → Nat) (hBound : ∀ w, initFuel w ≤ H_max) :
    ∀ (t : Nat) (w : Fin N), H_max ≤ t → (unifiedIter H_max fires initFuel t).fuel w = 0 := by
  intro t w ht
  rw [unified_dag_fuel_decay H_max fires rk hDag initFuel t w]
  have hb := hBound w
  omega

/-- Unit-speed outward escape trajectory `(pos, remFuel)` on `ℕ` (`1` spatial hop per fuel tick). -/
def openEscapeStep (st : Nat × Nat) : Nat × Nat :=
  if st.2 = 0 then (st.1, 0) else (st.1 + 1, st.2 - 1)

def openEscapeIter (H_max : Nat) : Nat → Nat × Nat
  | 0 => (0, H_max)
  | t + 1 => openEscapeStep (openEscapeIter H_max t)

theorem open_escape_exact_trajectory (H_max t : Nat) :
    openEscapeIter H_max t = (min t H_max, H_max - t) := by
  induction t with
  | zero => simp [openEscapeIter]
  | succ t ih =>
    simp only [openEscapeIter, ih, openEscapeStep]
    by_cases hle : H_max ≤ t
    · have hz : H_max - t = 0 := by omega
      have hmin1 : min t H_max = H_max := by omega
      have hmin2 : min (t + 1) H_max = H_max := by omega
      have hz2 : H_max - (t + 1) = 0 := by omega
      simp [hz, hmin1, hmin2, hz2]
    · have hpos : H_max - t ≠ 0 := by omega
      have hmin1 : min t H_max = t := by omega
      have hmin2 : min (t + 1) H_max = t + 1 := by omega
      have hsub : H_max - t - 1 = H_max - (t + 1) := by omega
      simp [hpos, hmin1, hmin2, hsub]

theorem open_escape_confined_within_horizon (H_max t : Nat) :
    (openEscapeIter H_max t).1 ≤ H_max ∧
    (H_max ≤ t → (openEscapeIter H_max t).2 = 0 ∧ (openEscapeIter H_max t).1 = H_max) := by
  rw [open_escape_exact_trajectory]
  refine ⟨by omega, ?_⟩
  intro ht
  exact ⟨by omega, by omega⟩

-- ============================================================================
-- 3. Eternal Mutual Survival vs Horizon-1 Extinction on the SAME `unifiedIter`
-- ============================================================================

/-- Alternating nilpotent schedule on `N = 2` cells (`0 → 1` on even ticks, `1 → 0` on odd ticks). -/
def dimerFires (t : Nat) (u v : Fin 2) : Bool :=
  if t % 2 == 0 then decide (u.val = 0 ∧ v.val = 1)
  else decide (u.val = 1 ∧ v.val = 0)

def dimerStateEven (H_max : Nat) : UnifiedNetState 2 where
  fuel := fun _ => H_max
  openDebt := fun _ _ => false

def dimerStateOdd (H_max : Nat) : UnifiedNetState 2 where
  fuel := fun _ => H_max - 1
  openDebt := fun u v => decide (u.val = 0 ∧ v.val = 1)

theorem fin2_cases (x : Fin 2) : x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ := by
  rcases x with ⟨val, hlt⟩
  have hv : val = 0 ∨ val = 1 := by omega
  rcases hv with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Exact 2-tick orbit of the alternating two-cell dimer on `unifiedIter` for **every** `H_max ≥ 2`. -/
theorem unified_dimer_exact_orbit (H_max t : Nat) (hH : 2 ≤ H_max) :
    unifiedIter H_max dimerFires (fun _ => H_max) t =
      if t % 2 = 0 then dimerStateEven H_max else dimerStateOdd H_max := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [unifiedIter, ih]
    have hpos0 : 0 < H_max := by omega
    have hnz0 : H_max ≠ 0 := by omega
    have hpos1 : 0 < H_max - 1 := by omega
    have hnz1 : H_max - 1 ≠ 0 := by omega
    by_cases heven : t % 2 = 0
    · have hodd : (t + 1) % 2 ≠ 0 := by omega
      have hbeq : (t % 2 == 0) = true := by simp [heven]
      simp only [heven, hodd, ↓reduceIte]
      apply unifiedNetState_ext
      · funext w
        rcases fin2_cases w with rfl | rfl <;>
          simp [unifiedStep, dimerStateEven, dimerStateOdd, closesCycle, anyFin, liveFire,
                dimerFires, hbeq, hnz0]
      · funext u v
        rcases fin2_cases u with rfl | rfl <;> rcases fin2_cases v with rfl | rfl <;>
          simp [unifiedStep, dimerStateEven, dimerStateOdd, liveFire, dimerFires, hbeq, hpos0]
    · have heven' : (t + 1) % 2 = 0 := by omega
      have hbeq : (t % 2 == 0) = false := by simp [heven]
      simp only [heven, heven', ↓reduceIte]
      apply unifiedNetState_ext
      · funext w
        rcases fin2_cases w with rfl | rfl <;>
          simp [unifiedStep, dimerStateEven, dimerStateOdd, closesCycle, anyFin, liveFire,
                dimerFires, hbeq, hpos1, hnz1]
      · funext u v
        rcases fin2_cases u with rfl | rfl <;> rcases fin2_cases v with rfl | rfl <;>
          simp [unifiedStep, dimerStateEven, dimerStateOdd, liveFire, dimerFires, hbeq, hpos1]

/-- Flagship mutual-reproduction survival theorem (`намерение.txt:76`) on the **unified** law:
    for any sustenance horizon `H_max ≥ 2`, two cells alternating `0 → 1` and `1 → 0` under
    `unifiedIter` remain **strictly alive forever** (`0 < fuel 0 ∧ 0 < fuel 1`, `∀ t ∈ ℕ`). -/
theorem unified_dimer_eternal_survival (H_max t : Nat) (hH : 2 ≤ H_max) :
    let st := unifiedIter H_max dimerFires (fun _ => H_max) t
    0 < st.fuel 0 ∧ 0 < st.fuel 1 := by
  dsimp only
  rw [unified_dimer_exact_orbit H_max t hH]
  by_cases heven : t % 2 = 0 <;> simp [heven, dimerStateEven, dimerStateOdd] <;> omega

/-- Sharp horizon threshold on the **exact same** `unifiedIter`:
    at `H_max = 1`, absorbing zero kills both cells on tick `1` before the `1 → 0` reply can revive
    them, so `fuel 0 = 0 ∧ fuel 1 = 0` for **all** `t ≥ 1`. -/
theorem unified_dimer_dies_at_horizon_one : ∀ (t : Nat), 1 ≤ t →
    (unifiedIter 1 dimerFires (fun _ => 1) t).fuel 0 = 0 ∧
    (unifiedIter 1 dimerFires (fun _ => 1) t).fuel 1 = 0
  | 0, ht => by omega
  | 1, _ => by decide
  | t + 2, _ => by
    rcases unified_dimer_dies_at_horizon_one (t + 1) (by omega) with ⟨hz0, hz1⟩
    let prev := unifiedIter 1 dimerFires (fun _ => 1) (t + 1)
    change (unifiedStep 1 (dimerFires (t + 1)) prev).fuel 0 = 0 ∧
           (unifiedStep 1 (dimerFires (t + 1)) prev).fuel 1 = 0
    dsimp [unifiedStep, prev]
    rw [hz0, hz1]
    simp

end Distinguishability
