import Distinguishability.CyclicPhaseAndRingPacket
import Distinguishability.CollectiveWork

namespace Distinguishability

/-!
# ReturnSpaceAndSignedZero: Signed Zero (`+0 / -0`), `2^D` Bit-Tape Ceiling, Two-Packet Funnel, and Echo Space

Pure finite Boolean and integer formalization (zero unproved holes, standard Lean 4 kernel
foundations, integer arithmetic, zero Mathlib, zero trigonometric or continuum dependencies):

1. **Signed Zero of Closure (`+0` vs `-0`) Separating Squares from Trees and Triangles:**
   - In `Q_8` (and its 8-element image in `S_16`), there are **exactly two** elements with zero
     external shift `q = 000`: `q8PlusZero = (false, false, false) = +1` (`+0` shift / direct sheet
     `+1:1`) and `q8MinusZero = (true, false, false) = -1` (`-0` shift / inverted spinor sheet `-1:1`).
   - For **every** anticommuting generator pair `A, B` in `Q_8` and **every** distinct pair of
     non-zero even impulses in `S_16`: palindromic backtrack along one's own trail (`A·B·B⁻¹·A⁻¹`
     and `A·B·B·A`) always returns to `+0` (`+1`), whereas traversing a closed square along two
     distinct arms (`A·B·A⁻¹·B⁻¹` and `A·B·A·B`) always lands at `-0` (`-1`, flipping the spinor
     sheet and future continuation while restoring `q_0`, returning to `+0` only on the second circuit).
   - On a triangular link `C = A·B`, mirror triangles carry opposite signs (`A·B·C⁻¹ = +1` vs
     `B·A·C⁻¹ = -1`, odd-cycle sign frustration).
   - Direct bridge to `two_child_work_decomposition` (`CollectiveWork.lean`): equal-width counter-waves
     `+p` and `-p` cancel external drift `(p + (-p))^2 = 0` (`000` shift) while doubling internal
     counter-retention work, and evaluating `counterWaveZeroSheet p (-p)` on side `A` vs side `B`
     maps any non-zero wave amplitude to the two **opposite** zero-shift sheets (`+0` vs `-0`) with
     opposite `S_16` continuations `nextAction`.

2. **`2^D` State Ceiling on `BVec N` and Absence of Collinear Midpoints in `√d_H`:**
   - Any family of pairwise distinct bit-tapes in `BVec N` completely determined by `D` coordinate
     positions has cardinality `≤ 2^D` (`≤ 8` at `D = 3`, for **every** `N : Nat`; in particular,
     since any `D`-dimensional rational subspace is determined by `D` pivot coordinate columns, at
     most `2^D` bit-tapes can lie in it).
   - For any three bit-tapes `x, y, z : BVec N`, the Euclidean step inner product satisfies
     `(y - x) · (z - y) = -popcnt((x ⊕ y) ∧ (y ⊕ z)) ≤ 0`, so no three pairwise distinct bit-tapes
     can form a straight-line Euclidean continuation in `(BVec N, √d_H)`.
   - Ontological consequence: high Gram rank (`6, 12, 1000...`) measures simultaneous coexistence
     of many periods (density of matter, richness of form, and memory capacity), not "extra empty
     4D/5D/6D spatial corridors"; squashing global bit-tape rank to `3` would leave at most `8` states.

3. **Integer Approach Funnel of Two Minimal 3D Packets and Locked Pair at `d = 1`:**
   - On `N = 16`, bringing two minimal translatable 3D packets closer in phase (`d = 7 .. 1`)
     compresses their joint `6 × 6` Gram determinant stepwise:
     `144 (d = 7, 9/9 commuting) → 144 (d = 6, symplectic edge contact 5/9) → 128 (d = 5) →`
     `96 (d = 4) → 80 (d = 3) → 48 (d = 2) → 0 (d = 1, 9/9 commuting)`.
   - Symbolically for **every** `N = m + 8 ≥ 8` at shift `d = 1`, both packets share the exact
     hinge tick `A_0 + B_0 - C_0 = B_1 + C_1 - A_1 = 2 e_2`, locking into a `rank = 5` bound pair
     (`det_6 G = 0`, `det_5 G_5 = 16 > 0`, trivial `5 × 5` integer kernel) with **`100%` mutual
     commutation across all `9` generator pairs** (each packet's internal `Q_8` preserved intact).

4. **Abelian Echo-Time Shell, Chinese Remainder Period Decomposition, and Heisenberg Contrast:**
   - For `3 M(r) = 4 r^3 + 6 r^2 + 8 r + 3`, proves exact divisibility by `3`, spherical shell
     `S(r) = M(r) - M(r - 1) = 4 r^2 + 2` (`∀ r ≥ 1`), `Δ³ M(r) = 8`, and `Δ⁴ M(r) = 0` (`∀ r : Nat`),
     matching the exact integer `ℓ_1`-sphere count on `ℤ³`.
   - Proves constructive Chinese Remainder isomorphism `ℤ_{p1*p2*p3} ≅ ℤ_{p1} × ℤ_{p2} × ℤ_{p3}`
     for arbitrary positive pairwise coprime periods `p1, p2, p3`.
   - Contrasts abelian `ℤ³` with the integer Heisenberg group `(x1,y1,z1)·(x2,y2,z2) =`
     `(x1+x2, y1+y2, z1+z2 + x1*y2)`: `4n`-step commutator `A^n B^n A^(-n) B^(-n) = C^(n^2)` gives
     quadratic drift, and non-backtracking two-step coincidence targets outside the source count
     `8` in Heisenberg vs `12` in commuting `ℤ³` and `0` on the free tree `F_3`.
-/

-- ============================================================================
-- 1. Signed Zero of Closure (`+0` vs `-0`), Squares vs Trees/Triangles, and Work Bridge
-- ============================================================================

/-- Direct zero-shift identity `+0` (`+1` in `Q_8`, sheet `+1:1`). -/
def q8PlusZero : Q8 := (false, false, false)

/-- Inverted zero-shift spinor identity `-0` (`-1` in `Q_8`, sheet `-1:1`). -/
def q8MinusZero : Q8 := (true, false, false)

/-- External ring-shift projection of `Q_8` matching `(q8ToRing3Aut g (000, false)).1`:
    `(false, true, false) ↦ 011 = ring3A`, `(false, false, true) ↦ 110 = ring3B`,
    `(false, true, true) ↦ 101 = ring3C`, and `(s, false, false) ↦ 000`. -/
def q8ShiftVec (g : Q8) : BVec 3 :=
  let (_, a, b) := g
  evenPair b a

def q8AntiCommutes (A B : Q8) : Bool :=
  q8Mul A B != q8Mul B A

/-- Exactly two elements of `Q_8` (and its 8-element subgroup in `Sym(Ω)`) have zero external shift
    `000 ∈ E_3`: `q8PlusZero = (false, false, false)` (`+0`, acting as `id` on `Ω`) and
    `q8MinusZero = (true, false, false)` (`-0`, preserving unsigned occupancy `q` while flipping
    the active continuation trigger `s ↦ !s` on `Ω`). -/
theorem q8_exact_two_signed_zeros :
    (allQ8.all fun g => q8ShiftVec g == (q8ToRing3Aut g (bvecZero 3, false)).1) &&
    ((allQ8.filter fun g => q8ShiftVec g == bvecZero 3) == [q8PlusZero, q8MinusZero]) &&
    (q8PlusZero != q8MinusZero) &&
    (q8Mul q8MinusZero q8MinusZero == q8PlusZero) &&
    (allRing3States.all fun st =>
      (q8ToRing3Aut q8PlusZero st == st) &&
      (q8ToRing3Aut q8MinusZero st == ring3FlipTrigger st) &&
      ((q8ToRing3Aut q8MinusZero st).1 == st.1) &&
      (nextAction (q8ToRing3Aut q8MinusZero st) != nextAction st)) = true := by
  decide

/-- Across **all** anticommuting generator pairs `(A, B)` in `Q_8` (`24` ordered pairs):
    1. Palindromic tree backtrack (`A·B·B⁻¹·A⁻¹` and `A·B·B·A`) lands in `+0` (`+1`);
    2. Closed square loop (`A·B·A⁻¹·B⁻¹` and `A·B·A·B`) lands in `-0` (`-1`), and only its double
       circuit `(A·B·A⁻¹·B⁻¹)²` returns to `+0` (`+1`);
    3. On `C = A·B`, mirror triangles have opposite signs: `A·B·C⁻¹ = +1` vs `B·A·C⁻¹ = -1`. -/
theorem q8_tree_backtrack_vs_square_and_triangle :
    let antiPairs :=
      (allQ8.flatMap fun A => allQ8.map fun B => (A, B)).filter fun p => q8AntiCommutes p.1 p.2
    (antiPairs.length == 24) &&
    (antiPairs.all fun (A, B) =>
      let treeInv := q8Mul (q8Mul (q8Mul A B) (q8Inv B)) (q8Inv A)
      let treeFwd := q8Mul (q8Mul (q8Mul A B) B) A
      let sqComm  := q8Mul (q8Mul (q8Mul A B) (q8Inv A)) (q8Inv B)
      let sqFwd   := q8Mul (q8Mul (q8Mul A B) A) B
      let C       := q8Mul A B
      let triPos  := q8Mul (q8Mul A B) (q8Inv C)
      let triNeg  := q8Mul (q8Mul B A) (q8Inv C)
      (treeInv == q8PlusZero) &&
      (treeFwd == q8PlusZero) &&
      (sqComm == q8MinusZero) &&
      (sqFwd == q8MinusZero) &&
      (q8Mul sqComm sqComm == q8PlusZero) &&
      (triPos == q8PlusZero) &&
      (triNeg == q8MinusZero)) = true := by
  decide

/-- Inverse of `ring3Trans x` in `Sym(Ω)` (`T_x³ = T_x⁻¹` since `T_x⁴ = id` on `E_3 \ {0}`). -/
def ring3TransInv (x : BVec 3) (st : Ring3State) : Ring3State :=
  advance (ring3Trans x) 3 st

theorem ring3TransInv_eq_flip (x : BVec 3) (st : Ring3State)
    (hxEven : inEvenRingSubspace x = true) (hxNz : x ≠ bvecZero 3) :
    ring3TransInv x st = ring3FlipTrigger (ring3Trans x st) := by
  have h := double_impulse_inverts_branch_quadruple_restores x (ring3Trans x st) hxEven hxNz
  exact h.2.1

def s16FastInv (x : BVec 3) (st : Ring3State) : Ring3State :=
  ring3FlipTrigger (ring3Trans x st)

def s16LoopFast (x y : BVec 3) (st0 : Ring3State) : Bool :=
  let Tx := ring3Trans x
  let Ty := ring3Trans y
  let TxInv := s16FastInv x
  let TyInv := s16FastInv y
  let TzInv := s16FastInv (bvecXor x y)
  let TcInv := fun s => TyInv (TxInv s)
  let st1 := Tx st0
  let st2 := Ty st1
  let sq1 := TyInv (TxInv st2)
  let sq2 := TyInv (TxInv (Ty (Tx sq1)))
  let triCompPos := Tx (Ty (TcInv st0))
  let triCompNeg := Ty (Tx (TcInv st0))
  let triP := TzInv st2
  let triN := TzInv (Tx (Ty st0))
  (TxInv st1 == st0) &&
  (Tx (TxInv st0) == st0) &&
  (TxInv (TyInv st2) == st0) &&
  (Tx (Ty st2) == st0) &&
  (sq1 == (st0.1, !st0.2)) &&
  (Ty (Tx st2) == (st0.1, !st0.2)) &&
  (nextAction sq1 != nextAction st0) &&
  (sq2 == st0) &&
  (triCompPos == st0) &&
  (triCompNeg == (st0.1, !st0.2)) &&
  (triP.1 == st0.1) &&
  (triN.1 == st0.1) &&
  (triP.2 == !triN.2)

def nonzeroEvenRing3 : List (BVec 3) := [ring3A, ring3B, ring3C]

theorem mem_nonzeroEvenRing3 (x : BVec 3)
    (hxEven : inEvenRingSubspace x = true) (hxNz : x ≠ bvecZero 3) :
    x ∈ nonzeroEvenRing3 := by
  match x with
  | .cons x0 (.cons x1 (.cons x2 .nil)) =>
    cases x0 <;> cases x1 <;> cases x2 <;>
      simp [inEvenRingSubspace, bvecOddPopcnt] at hxEven
    · exact False.elim (hxNz rfl)
    · decide
    · decide
    · decide

theorem s16_loop_check_pair (x y : BVec 3)
    (hx : x ∈ nonzeroEvenRing3) (hy : y ∈ nonzeroEvenRing3) (hne : x ≠ y) :
    (allRing3States.all fun st0 => s16LoopFast x y st0) = true := by
  simp only [nonzeroEvenRing3, List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact False.elim (hne rfl)
  · decide
  · decide
  · decide
  · exact False.elim (hne rfl)
  · decide
  · decide
  · decide
  · exact False.elim (hne rfl)

/-- Universal theorem in the 16-state unsigned automaton `S_16` (`Ω = BVec 3 × Bool`):
    for **every** distinct pair of non-zero even ring impulses `x, y ∈ E_3 \ {0}` (`x ≠ y`) and
    **every** start `st0 = (q0, s0)`:
    1. `T_x⁻¹` is the exact two-sided inverse of `T_x`;
    2. Palindromic backtrack `(T_x⁻¹ ∘ T_y⁻¹ ∘ T_y ∘ T_x)(st0) = st0` and
       `(T_x ∘ T_y ∘ T_y ∘ T_x)(st0) = st0` (`+0`: restores both `q0` and continuation branch `s0`);
    3. Closed square loop `(T_y⁻¹ ∘ T_x⁻¹ ∘ T_y ∘ T_x)(st0) = (q0, !s0)` and
       `(T_y ∘ T_x ∘ T_y ∘ T_x)(st0) = (q0, !s0)` (`-0`: restores `q0`, flips `s0` and `nextAction`,
       and returns to `st0` after traversing the square twice);
    4. For `T_C = T_x ∘ T_y` (`T_C⁻¹ = T_y⁻¹ ∘ T_x⁻¹`), the matched triangle `(T_x ∘ T_y ∘ T_C⁻¹)(st0) = st0`
       gives `+0` while the mirror triangle `(T_y ∘ T_x ∘ T_C⁻¹)(st0) = (q0, !s0)` gives `-0`
       (and closing by single impulse `T_{x ⊕ y}⁻¹` likewise lands on opposite sheets `s_+ = !s_-`). -/
theorem s16_tree_backtrack_vs_square_and_triangle (x y : BVec 3) (st0 : Ring3State)
    (hxEven : inEvenRingSubspace x = true) (hyEven : inEvenRingSubspace y = true)
    (hxNz : x ≠ bvecZero 3) (hyNz : y ≠ bvecZero 3) (hxyNe : x ≠ y) :
    let Tx := ring3Trans x
    let Ty := ring3Trans y
    let TxInv := ring3TransInv x
    let TyInv := ring3TransInv y
    let TzInv := ring3TransInv (bvecXor x y)
    let TcInv := fun s => TyInv (TxInv s)
    let sq := fun s => TyInv (TxInv (Ty (Tx s)))
    TxInv (Tx st0) = st0 ∧
    Tx (TxInv st0) = st0 ∧
    TxInv (TyInv (Ty (Tx st0))) = st0 ∧
    Tx (Ty (Ty (Tx st0))) = st0 ∧
    sq st0 = (st0.1, !st0.2) ∧
    Ty (Tx (Ty (Tx st0))) = (st0.1, !st0.2) ∧
    nextAction (sq st0) ≠ nextAction st0 ∧
    sq (sq st0) = st0 ∧
    Tx (Ty (TcInv st0)) = st0 ∧
    Ty (Tx (TcInv st0)) = (st0.1, !st0.2) ∧
    (TzInv (Ty (Tx st0))).1 = st0.1 ∧
    (TzInv (Tx (Ty st0))).1 = st0.1 ∧
    (TzInv (Ty (Tx st0))).2 = !(TzInv (Tx (Ty st0))).2 := by
  have hzEven : inEvenRingSubspace (bvecXor x y) = true := by
    dsimp [inEvenRingSubspace] at hxEven hyEven ⊢
    rw [bvecOddPopcnt_xor]
    revert hxEven hyEven; cases bvecOddPopcnt x <;> cases bvecOddPopcnt y <;> simp
  have hzNz : bvecXor x y ≠ bvecZero 3 := by
    intro hz0
    have heq : x = y := by
      have h1 := congrArg (fun w => bvecXor w y) hz0
      rw [bvecXor_assoc, bvecXor_self, bvecXor_zero_right, bvecXor_zero_left] at h1
      exact h1
    exact hxyNe heq
  have hxInv : ring3TransInv x = s16FastInv x := funext fun s => ring3TransInv_eq_flip x s hxEven hxNz
  have hyInv : ring3TransInv y = s16FastInv y := funext fun s => ring3TransInv_eq_flip y s hyEven hyNz
  have hzInv : ring3TransInv (bvecXor x y) = s16FastInv (bvecXor x y) :=
    funext fun s => ring3TransInv_eq_flip (bvecXor x y) s hzEven hzNz
  dsimp only
  rw [hxInv, hyInv, hzInv]
  have hpair := s16_loop_check_pair x y
    (mem_nonzeroEvenRing3 x hxEven hxNz) (mem_nonzeroEvenRing3 y hyEven hyNz) hxyNe
  rw [List.all_eq_true] at hpair
  have hst := hpair st0 (mem_allRing3States st0)
  dsimp [s16LoopFast] at hst
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hst
  rcases hst with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

def readCounterPole (side : Bool) (p : Int) : Int :=
  if side then -p else p

/-- Wave-driven readout mapping a counter-propagating pair `(pA, pB)` to a zero-shift `Q_8` sheet:
    requires vanishing net drift `pA + pB = 0` (`000` shift) and non-zero observed half-wave
    amplitude `obs` (`0 < obs ↦ +0`, `obs < 0 ↦ -0`, `obs = 0 ↦ none`). -/
def counterWaveZeroSheet (pA pB : Int) (side : Bool) : Option Q8 :=
  if pA + pB != 0 then none
  else
    let obs := if side then pB else pA
    if 0 < obs then some q8PlusZero
    else if obs < 0 then some q8MinusZero
    else none

/-- Direct bridge to `two_child_work_decomposition` and `opposite_returns_keep_positive_internal_work`
    (`CollectiveWork.lean`):
    for equal-width counter-waves `+p` and `-p` (`m = w`, `n = w`, `q = -p`):
    1. External net displacement vanishes (`(p + (-p))^2 = 0`), matching zero shift `000`;
    2. Total retained work decomposes via `two_child_work_decomposition` into zero external drift
       plus doubled internal counter-work `4 * w^2 * p^2`;
    3. At `p = 0` no sheet is excited (`none`), whereas for **every** `p ≠ 0`, `counterWaveZeroSheet`
       on side `A` (`false`) and side `B` (`true`) yields two **distinct** zero-shift `Q_8` elements
       `gA ≠ gB` (`q8Mul gA gB = q8MinusZero`) whose `S_16` actions preserve unsigned occupancy `q`
       while selecting **opposite** future continuations `nextAction` on every state `st ∈ Ω`. -/
theorem signed_zero_counterwave_work_and_pole_readout (w p : Int) :
    (p + (-p)) * (p + (-p)) = 0 ∧
    (w + w) * (w * p * p + w * (-p) * (-p)) =
      w * w * (p + (-p)) * (p + (-p)) + (w * p - w * (-p)) * (w * p - w * (-p)) ∧
    (w + w) * (w * p * p + w * (-p) * (-p)) = 4 * (w * w) * (p * p) ∧
    p * p + (-p) * (-p) = 2 * (p * p) ∧
    readCounterPole false p + readCounterPole true p = 0 ∧
    counterWaveZeroSheet 0 0 false = none ∧
    counterWaveZeroSheet 0 0 true = none ∧
    (0 < p → counterWaveZeroSheet p (-p) false = some q8PlusZero ∧
             counterWaveZeroSheet p (-p) true = some q8MinusZero) ∧
    (p < 0 → counterWaveZeroSheet p (-p) false = some q8MinusZero ∧
             counterWaveZeroSheet p (-p) true = some q8PlusZero) ∧
    (p ≠ 0 → ∃ gA gB : Q8,
      counterWaveZeroSheet p (-p) false = some gA ∧
      counterWaveZeroSheet p (-p) true = some gB ∧
      q8ShiftVec gA = bvecZero 3 ∧
      q8ShiftVec gB = bvecZero 3 ∧
      gA ≠ gB ∧
      q8Mul gA gB = q8MinusZero ∧
      ∀ st : Ring3State,
        (q8ToRing3Aut gA st).1 = st.1 ∧
        (q8ToRing3Aut gB st).1 = st.1 ∧
        nextAction (q8ToRing3Aut gA st) ≠ nextAction (q8ToRing3Aut gB st)) := by
  have hDecomp := two_child_work_decomposition w w p (-p)
  have hInternal := opposite_returns_keep_positive_internal_work p
  have hSum0 : (p + (-p) != 0) = false := by
    have hz : p + (-p) = 0 := by omega
    rw [hz]; rfl
  have hActBool :
      (allRing3States.all fun st =>
        (q8ToRing3Aut q8PlusZero st == st) &&
        ((q8ToRing3Aut q8MinusZero st).1 == st.1) &&
        (nextAction (q8ToRing3Aut q8MinusZero st) != nextAction (q8ToRing3Aut q8PlusZero st))) = true := by
    decide
  have hActDiff : ∀ st : Ring3State,
      (q8ToRing3Aut q8PlusZero st).1 = st.1 ∧
      (q8ToRing3Aut q8MinusZero st).1 = st.1 ∧
      nextAction (q8ToRing3Aut q8PlusZero st) ≠ nextAction (q8ToRing3Aut q8MinusZero st) := by
    intro st
    rw [List.all_eq_true] at hActBool
    have hst := hActBool st (mem_allRing3States st)
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hst
    rcases hst with ⟨⟨hpId, hm1⟩, hmAct⟩
    have hp1 : (q8ToRing3Aut q8PlusZero st).1 = st.1 := congrArg Prod.fst hpId
    exact ⟨hp1, hm1, Ne.symm hmAct⟩
  have hPosA : 0 < p → counterWaveZeroSheet p (-p) false = some q8PlusZero := by
    intro hpPos
    dsimp [counterWaveZeroSheet]
    rw [hSum0]; dsimp
    split
    · rfl
    · omega
  have hPosB : 0 < p → counterWaveZeroSheet p (-p) true = some q8MinusZero := by
    intro hpPos
    dsimp [counterWaveZeroSheet]
    rw [hSum0]; dsimp
    split
    · omega
    · split
      · rfl
      · omega
  have hNegA : p < 0 → counterWaveZeroSheet p (-p) false = some q8MinusZero := by
    intro hpNeg
    dsimp [counterWaveZeroSheet]
    rw [hSum0]; dsimp
    split
    · omega
    · rfl
  have hNegB : p < 0 → counterWaveZeroSheet p (-p) true = some q8PlusZero := by
    intro hpNeg
    dsimp [counterWaveZeroSheet]
    rw [hSum0]; dsimp
    split
    · rfl
    · omega
  refine ⟨by grind, hDecomp, by grind, hInternal, by dsimp [readCounterPole]; omega, rfl, rfl,
          fun hpPos => ⟨hPosA hpPos, hPosB hpPos⟩,
          fun hpNeg => ⟨hNegA hpNeg, hNegB hpNeg⟩, ?_⟩
  intro hpNz
  by_cases hpPos : 0 < p
  · exact ⟨q8PlusZero, q8MinusZero, hPosA hpPos, hPosB hpPos, rfl, rfl, by decide, by decide, hActDiff⟩
  · have hpNeg : p < 0 := by omega
    refine ⟨q8MinusZero, q8PlusZero, hNegA hpNeg, hNegB hpNeg, rfl, rfl, by decide, by decide, ?_⟩
    intro st
    rcases hActDiff st with ⟨h1, h2, hne⟩
    exact ⟨h2, h1, Ne.symm hne⟩

-- ============================================================================
-- 2. `2^D` Ceiling for Global Bit-Tape Rank and Non-Collinearity in `(BVec N, √d_H)`
-- ============================================================================

def DistinctList {α : Type} : List α → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x ≠ y) ∧ DistinctList xs

def eraseFirst {β : Type} [DecidableEq β] (b : β) : List β → List β
  | [] => []
  | y :: ys => if y = b then ys else y :: eraseFirst b ys

theorem length_eq_succ_eraseFirst {β : Type} [DecidableEq β] (b : β) :
    ∀ (ys : List β), b ∈ ys → ys.length = (eraseFirst b ys).length + 1
  | [], h => by simp at h
  | y :: ys, h => by
    dsimp [eraseFirst]
    by_cases hy : y = b
    · simp [hy]
    · simp only [List.mem_cons] at h
      rcases h with rfl | hmem
      · exact False.elim (hy rfl)
      · simp [hy, length_eq_succ_eraseFirst b ys hmem]

theorem mem_eraseFirst_of_ne {β : Type} [DecidableEq β] (b z : β) :
    ∀ (ys : List β), z ∈ ys → z ≠ b → z ∈ eraseFirst b ys
  | [], h, _ => by simp at h
  | y :: ys, h, hne => by
    by_cases hy : y = b
    · simp only [eraseFirst, hy, ↓reduceIte]
      simp only [List.mem_cons] at h
      rcases h with rfl | hmem
      · exact False.elim (hne hy)
      · exact hmem
    · simp only [eraseFirst, hy, ↓reduceIte, List.mem_cons]
      simp only [List.mem_cons] at h
      rcases h with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr (mem_eraseFirst_of_ne b z ys hmem hne)

theorem length_le_of_distinct_inj_into {α β : Type} [DecidableEq β] (f : α → β) :
    ∀ (xs : List α) (univ : List β),
      DistinctList xs →
      (∀ x ∈ xs, f x ∈ univ) →
      (∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) →
      xs.length ≤ univ.length
  | [], _, _, _, _ => Nat.zero_le _
  | a :: as, univ, ⟨haNe, hDist⟩, hMem, hInj => by
    have haSelf : a ∈ a :: as := List.Mem.head as
    have hfa : f a ∈ univ := hMem a haSelf
    have hLenUniv : univ.length = (eraseFirst (f a) univ).length + 1 :=
      length_eq_succ_eraseFirst (f a) univ hfa
    have hMemTail : ∀ x ∈ as, f x ∈ eraseFirst (f a) univ := by
      intro x hx
      have hxMem : x ∈ a :: as := List.Mem.tail a hx
      have hne : f x ≠ f a := by
        intro heq
        have hxa : x = a := hInj x hxMem a haSelf heq
        exact haNe x hx hxa.symm
      exact mem_eraseFirst_of_ne (f a) (f x) univ (hMem x hxMem) hne
    have hInjTail : ∀ x ∈ as, ∀ y ∈ as, f x = f y → x = y :=
      fun x hx y hy heq => hInj x (List.Mem.tail a hx) y (List.Mem.tail a hy) heq
    have ih := length_le_of_distinct_inj_into f as (eraseFirst (f a) univ) hDist hMemTail hInjTail
    simp only [List.length_cons]
    omega

theorem length_flatMap_pair {α β : Type} (xs : List α) (f g : α → β) :
    (xs.flatMap fun x => [f x, g x]).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons _ tail ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons, ih]
    omega

theorem allBVec_length : ∀ (D : Nat), (allBVec D).length = 2 ^ D
  | 0 => rfl
  | D + 1 => by
    dsimp [allBVec]
    rw [length_flatMap_pair, allBVec_length D, Nat.pow_succ]
    omega

/-- Restriction of a bit-tape `x : BVec N` to `D` coordinate indices `coords : Fin D → Nat`. -/
def projectCoords {N : Nat} : {D : Nat} → (Fin D → Nat) → BVec N → BVec D
  | 0, _, _ => .nil
  | D + 1, coords, x =>
    .cons (bvecGetNat x (coords ⟨0, Nat.zero_lt_succ D⟩))
          (projectCoords (fun i : Fin D => coords ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) x)

/-- Universal `2^D` ceiling on `BVec N` (`∀ N D : Nat`):
    any duplicate-free collection `states : List (BVec N)` whose elements are uniquely determined
    by `D` coordinate positions (`projectCoords coords` injective on `states`) contains **at most
    `2^D` states**, regardless of how large the ambient period `N` is.
    Hence high Gram rank in `BVec N` expresses the simultaneous coexistence of many periods
    (matter density, composite form, and memory capacity), never "extra empty spatial axes":
    compressing global bit-tape rank to `D = 3` would cap the entire universe at `2^3 = 8` states. -/
theorem bvec_states_determined_by_D_coords_le_pow2 {N D : Nat}
    (coords : Fin D → Nat) (states : List (BVec N))
    (hDistinct : DistinctList states)
    (hDet : ∀ x ∈ states, ∀ y ∈ states,
      projectCoords coords x = projectCoords coords y → x = y) :
    states.length ≤ 2 ^ D := by
  have hle := length_le_of_distinct_inj_into (projectCoords coords) states (allBVec D)
    hDistinct (fun x _ => mem_allBVec (projectCoords coords x)) hDet
  rw [allBVec_length D] at hle
  exact hle

/-- Explicit `D = 3` specialization (`∀ N : Nat`): any duplicate-free family of bit-tapes in
    `BVec N` determined by `3` coordinates (or any injective `3`-bit summary `π : BVec N → BVec 3`)
    has **at most `8` distinct states**. -/
theorem bvec_states_determined_by_three_coords_le_eight {N : Nat}
    (π : BVec N → BVec 3) (states : List (BVec N))
    (hDistinct : DistinctList states)
    (hDet : ∀ x ∈ states, ∀ y ∈ states, π x = π y → x = y) :
    states.length ≤ 8 := by
  have hle := length_le_of_distinct_inj_into π states (allBVec 3)
    hDistinct (fun x _ => mem_allBVec (π x)) hDet
  have h8 : (allBVec 3).length = 8 := rfl
  rw [h8] at hle
  exact hle

def bitToInt (b : Bool) : Int := if b then 1 else 0

theorem bitToInt_inj {a b : Bool} (h : bitToInt a = bitToInt b) : a = b := by
  cases a <;> cases b <;> dsimp [bitToInt] at h <;> first | rfl | omega

theorem bvec_ext_nat : ∀ {N : Nat} (x y : BVec N),
    (∀ p : Nat, p < N → bvecGetNat x p = bvecGetNat y p) → x = y
  | 0, .nil, .nil, _ => rfl
  | N + 1, .cons bx xs, .cons by_ ys, h => by
    have h0 : bx = by_ := h 0 (Nat.zero_lt_succ N)
    have htail : xs = ys := bvec_ext_nat xs ys (fun p hp => h (p + 1) (Nat.succ_lt_succ hp))
    rw [h0, htail]

def bvecConsHead {D : Nat} : BVec (D + 1) → Bool
  | .cons b _ => b

def bvecConsTail {D : Nat} : BVec (D + 1) → BVec D
  | .cons _ bs => bs

theorem projectCoords_eq_iff {N : Nat} : ∀ {D : Nat} (coords : Fin D → Nat) (x y : BVec N),
    projectCoords coords x = projectCoords coords y ↔
      ∀ i : Fin D, bvecGetNat x (coords i) = bvecGetNat y (coords i)
  | 0, _, _, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | D + 1, coords, x, y => by
    dsimp [projectCoords]
    constructor
    · intro h i
      have h0 : bvecGetNat x (coords ⟨0, Nat.zero_lt_succ D⟩) =
          bvecGetNat y (coords ⟨0, Nat.zero_lt_succ D⟩) := congrArg bvecConsHead h
      have htail :
          projectCoords (fun j : Fin D => coords ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) x =
          projectCoords (fun j : Fin D => coords ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) y :=
        congrArg bvecConsTail h
      match i with
      | ⟨0, _⟩ => exact h0
      | ⟨k + 1, hk⟩ =>
        exact (projectCoords_eq_iff
          (fun j : Fin D => coords ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) x y).mp htail
          ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    · intro hall
      have h0 : bvecGetNat x (coords 0) = bvecGetNat y (coords 0) := hall 0
      have htail := (projectCoords_eq_iff
        (fun j : Fin D => coords ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) x y).mpr
        (fun j => hall ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
      congr 1

/-- Euclidean inner product `∑_{p < N} u(p) v(p)` on integer tapes of length `N`. -/
def intVecDot : (N : Nat) → (Nat → Int) → (Nat → Int) → Int
  | 0, _, _ => 0
  | n + 1, u, v => intVecDot n u v + u n * v n

theorem intVecDot_comm : ∀ (N : Nat) (u v : Nat → Int),
    intVecDot N u v = intVecDot N v u
  | 0, _, _ => rfl
  | n + 1, u, v => by
    simp only [intVecDot, intVecDot_comm n u v]; grind

theorem intVecDot_sub_left : ∀ (N : Nat) (a b w : Nat → Int),
    intVecDot N (fun p => a p - b p) w = intVecDot N a w - intVecDot N b w
  | 0, _, _, _ => rfl
  | n + 1, a, b, w => by
    simp only [intVecDot, intVecDot_sub_left n a b w]; grind

theorem intVecDot_mul_left : ∀ (N : Nat) (c : Int) (a w : Nat → Int),
    intVecDot N (fun p => c * a p) w = c * intVecDot N a w
  | 0, _, _, _ => by simp [intVecDot]
  | n + 1, c, a, w => by
    simp only [intVecDot, intVecDot_mul_left n c a w]; grind

theorem intVecDot_sumFin_left (N : Nat) : ∀ {D : Nat} (c : Fin D → Int)
    (u : Fin D → Nat → Int) (w : Nat → Int),
    intVecDot N (fun p => sumFin (fun r => c r * u r p)) w =
      sumFin (fun r => c r * intVecDot N (u r) w)
  | 0, _, _, w => by
    have hz : intVecDot N (fun _ => (0 : Int)) w = 0 := by
      induction N with
      | zero => rfl
      | succ n ih => simp [intVecDot, ih]
    simpa [sumFin] using hz
  | D + 1, c, u, w => by
    have hadd : ∀ (a b : Nat → Int),
        intVecDot N (fun p => a p + b p) w = intVecDot N a w + intVecDot N b w := by
      intro a b
      induction N with
      | zero => rfl
      | succ n ih => simp only [intVecDot, ih]; grind
    simp only [sumFin, hadd, intVecDot_mul_left]
    rw [intVecDot_sumFin_left N
      (fun i : Fin D => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (fun i : Fin D => u ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) w]

theorem intVecDot_self_nonneg : ∀ (N : Nat) (w : Nat → Int), 0 ≤ intVecDot N w w
  | 0, _ => by simp [intVecDot]
  | n + 1, w => by
    have ih := intVecDot_self_nonneg n w
    have hsq : 0 ≤ w n * w n := int_sq_nonneg (w n)
    simp only [intVecDot]; omega

theorem intVecDot_self_eq_zero_iff : ∀ (N : Nat) (w : Nat → Int),
    intVecDot N w w = 0 ↔ ∀ p : Nat, p < N → w p = 0
  | 0, _ => ⟨fun _ _ hp => by omega, fun _ => rfl⟩
  | n + 1, w => by
    simp only [intVecDot]
    have ihNonneg := intVecDot_self_nonneg n w
    have hsqNonneg : 0 ≤ w n * w n := int_sq_nonneg (w n)
    constructor
    · intro hz p hp
      have hz1 : intVecDot n w w = 0 := by omega
      have hz2 : w n * w n = 0 := by omega
      by_cases hpn : p < n
      · exact (intVecDot_self_eq_zero_iff n w).mp hz1 p hpn
      · have hpeq : p = n := by omega
        subst hpeq
        rcases Int.mul_eq_zero.mp hz2 with h0 | h0 <;> exact h0
    · intro hall
      have hz1 : intVecDot n w w = 0 :=
        (intVecDot_self_eq_zero_iff n w).mpr (fun p hp => hall p (by omega))
      have hz2 : w n = 0 := hall n (by omega)
      rw [hz1, hz2]; rfl

/-- Exact bridge from a Gram-matrix kernel relation `G(u_0, ..., u_{D-1}, v) · (-c, d) = 0`
    (`d ≠ 0`) to coordinatewise integer-cleared span `d * v(p) = ∑_{r < D} c_r u_r(p)`. -/
theorem gram_kernel_implies_int_span (N D : Nat) (u : Fin D → Nat → Int)
    (v : Nat → Int) (d : Int) (c : Fin D → Int)
    (hGramU : ∀ r : Fin D, d * intVecDot N (u r) v =
      sumFin (fun s => c s * intVecDot N (u r) (u s)))
    (hGramV : d * intVecDot N v v =
      sumFin (fun s => c s * intVecDot N v (u s))) :
    ∀ p : Nat, p < N → d * v p = sumFin (fun r => c r * u r p) := by
  let w : Nat → Int := fun p => d * v p - sumFin (fun s => c s * u s p)
  have hwU : ∀ r : Fin D, intVecDot N (u r) w = 0 := by
    intro r
    have hcomm : intVecDot N (u r) w = intVecDot N w (u r) := intVecDot_comm N (u r) w
    rw [hcomm]
    dsimp [w]
    rw [intVecDot_sub_left, intVecDot_mul_left, intVecDot_sumFin_left,
        intVecDot_comm N v (u r)]
    have hsub : sumFin (fun s => c s * intVecDot N (u s) (u r)) =
        sumFin (fun s => c s * intVecDot N (u r) (u s)) := by
      congr 1; funext s; rw [intVecDot_comm N (u s) (u r)]
    rw [hsub, hGramU r]; omega
  have hwV : intVecDot N v w = 0 := by
    have hcomm : intVecDot N v w = intVecDot N w v := intVecDot_comm N v w
    rw [hcomm]
    dsimp [w]
    rw [intVecDot_sub_left, intVecDot_mul_left, intVecDot_sumFin_left]
    have hsub : sumFin (fun s => c s * intVecDot N (u s) v) =
        sumFin (fun s => c s * intVecDot N v (u s)) := by
      congr 1; funext s; rw [intVecDot_comm N (u s) v]
    rw [hsub, hGramV]; omega
  have hww : intVecDot N w w = 0 := by
    have hexpand : intVecDot N w w =
        d * intVecDot N v w - sumFin (fun r => c r * intVecDot N (u r) w) := by
      conv => lhs; dsimp [w]
      rw [intVecDot_sub_left, intVecDot_mul_left, intVecDot_sumFin_left]
    rw [hexpand, hwV]
    have hsum0 : sumFin (fun r => c r * intVecDot N (u r) w) = 0 := by
      apply sumFin_eq_zero
      intro r; rw [hwU r, Int.mul_zero]
    rw [hsum0]; omega
  intro p hp
  have hwp : w p = 0 := (intVecDot_self_eq_zero_iff N w).mp hww p hp
  dsimp [w] at hwp
  omega

def findNonzeroBelow : (n : Nat) → (Nat → Int) → Option Nat
  | 0, _ => none
  | n + 1, f =>
    match findNonzeroBelow n f with
    | some p => some p
    | none => if f n != 0 then some n else none

theorem findNonzeroBelow_some : ∀ (n p : Nat) (f : Nat → Int),
    findNonzeroBelow n f = some p → p < n ∧ f p ≠ 0
  | 0, _, _, h => nomatch h
  | n + 1, p, f, h => by
    dsimp [findNonzeroBelow] at h
    cases hrec : findNonzeroBelow n f with
    | some q =>
      rw [hrec] at h
      injection h with hqp; subst hqp
      rcases findNonzeroBelow_some n q f hrec with ⟨hlt, hnz⟩
      exact ⟨by omega, hnz⟩
    | none =>
      rw [hrec] at h
      dsimp at h
      split at h
      · rename_i hfn
        injection h with hnp; subst hnp
        simp only [bne_iff_ne] at hfn
        exact ⟨by omega, hfn⟩
      · nomatch h

theorem findNonzeroBelow_none : ∀ (n : Nat) (f : Nat → Int),
    findNonzeroBelow n f = none → ∀ p : Nat, p < n → f p = 0
  | 0, _, _, _, hp => by omega
  | n + 1, f, h, p, hp => by
    dsimp [findNonzeroBelow] at h
    cases hrec : findNonzeroBelow n f with
    | some q =>
      rw [hrec] at h; nomatch h
    | none =>
      rw [hrec] at h
      dsimp at h
      split at h
      · nomatch h
      · rename_i hfn
        by_cases hpn : p < n
        · exact findNonzeroBelow_none n f hrec p hpn
        · have hpeq : p = n := by omega
          subst hpeq
          simp only [bne_iff_ne, Decidable.not_not] at hfn
          exact hfn

/-- Constructive Gaussian pivot column selector extracting `D` coordinate indices from `D`
    integer spanning rows `u : Fin D → Nat → Int` on `0 .. N - 1`. -/
def pivotCoords (N : Nat) : (D : Nat) → (Fin D → Nat → Int) → (Fin D → Nat)
  | 0, _ => fun i => Fin.elim0 i
  | D + 1, u =>
    let u0 := u 0
    let uTail : Fin D → Nat → Int := fun r => u ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩
    match findNonzeroBelow N u0 with
    | none =>
      let tailCoords := pivotCoords N D uTail
      fun i => match i with
        | ⟨0, _⟩ => 0
        | ⟨k + 1, hk⟩ => tailCoords ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    | some p0 =>
      let piv := u0 p0
      let uElim : Fin D → Nat → Int := fun r p => piv * uTail r p - uTail r p0 * u0 p
      let tailCoords := pivotCoords N D uElim
      fun i => match i with
        | ⟨0, _⟩ => p0
        | ⟨k + 1, hk⟩ => tailCoords ⟨k, Nat.lt_of_succ_lt_succ hk⟩

theorem sumFin_elim : ∀ {D : Nat} (piv u0p : Int) (c w0 wp : Fin D → Int),
    (- sumFin (fun r => c r * w0 r)) * u0p + piv * sumFin (fun r => c r * wp r) =
      sumFin (fun r => c r * (piv * wp r - w0 r * u0p))
  | 0, _, _, _, _, _ => by simp [sumFin]
  | D + 1, piv, u0p, c, w0, wp => by
    simp only [sumFin]
    have ih := sumFin_elim piv u0p
      (fun i : Fin D => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (fun i : Fin D => w0 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (fun i : Fin D => wp ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    grind

theorem sumFin_diff_comb : ∀ {D : Nat} (a b : Int) (cx cy up : Fin D → Int),
    a * sumFin (fun r => cx r * up r) - b * sumFin (fun r => cy r * up r) =
      sumFin (fun r => (a * cx r - b * cy r) * up r)
  | 0, _, _, _, _, _ => by simp [sumFin]
  | D + 1, a, b, cx, cy, up => by
    simp only [sumFin]
    have ih := sumFin_diff_comb a b
      (fun i : Fin D => cx ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (fun i : Fin D => cy ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (fun i : Fin D => up ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    grind

theorem int_mul_ne_zero {a b : Int} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro hab
  rcases Int.mul_eq_zero.mp hab with h0 | h0
  · exact ha h0
  · exact hb h0

theorem pivotCoords_zero_of_span (N : Nat) : ∀ (D : Nat) (u : Fin D → Nat → Int)
    (v : Nat → Int) (d : Int) (c : Fin D → Int),
    d ≠ 0 →
    (∀ p : Nat, p < N → d * v p = sumFin (fun r => c r * u r p)) →
    (∀ i : Fin D, v (pivotCoords N D u i) = 0) →
    ∀ p : Nat, p < N → v p = 0
  | 0, _, v, d, _, hd, hSpan, _, p, hp => by
    have h0 : d * v p = 0 := by simpa [sumFin] using hSpan p hp
    rcases Int.mul_eq_zero.mp h0 with h1 | h2
    · exact False.elim (hd h1)
    · exact h2
  | D + 1, u, v, d, c, hd, hSpan, hVanish, p, hp => by
    let u0 := u 0
    let uTail : Fin D → Nat → Int := fun r => u ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩
    let c0 := c 0
    let cTail : Fin D → Int := fun r => c ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩
    cases hfind : findNonzeroBelow N (u 0) with
    | none =>
      have hu0Zero := findNonzeroBelow_none N (u 0) hfind
      have hTailSpan : ∀ q : Nat, q < N → d * v q = sumFin (fun r => cTail r * uTail r q) := by
        intro q hq
        have hsq := hSpan q hq
        simp only [sumFin] at hsq
        have hz : u ⟨0, Nat.zero_lt_succ D⟩ q = 0 := hu0Zero q hq
        rw [hz] at hsq
        dsimp [cTail, uTail]
        omega
      have hTailVanish : ∀ r : Fin D, v (pivotCoords N D uTail r) = 0 := by
        intro ⟨k, hk⟩
        have hv := hVanish ⟨k + 1, Nat.succ_lt_succ hk⟩
        dsimp [pivotCoords, uTail] at hv
        rw [hfind] at hv
        exact hv
      exact pivotCoords_zero_of_span N D uTail v d cTail hd hTailSpan hTailVanish p hp
    | some p0 =>
      rcases findNonzeroBelow_some N p0 (u 0) hfind with ⟨hp0Lt, hpivNz⟩
      let piv := u0 p0
      let uElim : Fin D → Nat → Int := fun r q => piv * uTail r q - uTail r p0 * u0 q
      have hvp0 : v p0 = 0 := by
        have hv0 := hVanish 0
        dsimp [pivotCoords] at hv0
        rw [hfind] at hv0
        exact hv0
      have hAtP0 : c0 * piv + sumFin (fun r => cTail r * uTail r p0) = 0 := by
        have hsp0 := hSpan p0 hp0Lt
        rw [hvp0] at hsp0
        simp only [sumFin] at hsp0
        change d * 0 = c0 * piv + sumFin (fun r => cTail r * uTail r p0) at hsp0
        omega
      have hc0Piv : c0 * piv = - sumFin (fun r => cTail r * uTail r p0) := by omega
      have hElimSpan : ∀ q : Nat, q < N →
          (piv * d) * v q = sumFin (fun r => cTail r * uElim r q) := by
        intro q hq
        have hsq := hSpan q hq
        simp only [sumFin] at hsq
        change d * v q = c0 * u0 q + sumFin (fun r => cTail r * uTail r q) at hsq
        have hmul : (piv * d) * v q =
            (c0 * piv) * u0 q + piv * sumFin (fun r => cTail r * uTail r q) := by grind
        rw [hc0Piv, sumFin_elim piv (u0 q) cTail (fun r => uTail r p0) (fun r => uTail r q)] at hmul
        exact hmul
      have hTailVanish : ∀ r : Fin D, v (pivotCoords N D uElim r) = 0 := by
        intro ⟨k, hk⟩
        have hv := hVanish ⟨k + 1, Nat.succ_lt_succ hk⟩
        dsimp [pivotCoords, u0, uTail, piv, uElim] at hv
        rw [hfind] at hv
        exact hv
      exact pivotCoords_zero_of_span N D uElim v (piv * d) cTail
        (int_mul_ne_zero hpivNz hd) hElimSpan hTailVanish p hp

def bvecCenteredInt {N : Nat} (x0 x : BVec N) (p : Nat) : Int :=
  bitToInt (bvecGetNat x p) - bitToInt (bvecGetNat x0 p)

/-- Unconditional Gram-rank-to-coordinates-to-`2^D` theorem (`∀ N D : Nat`):
    if every bit-tape `x ∈ states` (centered at `x0`) has a non-degenerate Gram-kernel dependency
    on `D` integer spanning vectors `u : Fin D → Nat → Int`, then the constructively extracted
    `D` pivot columns `coords := pivotCoords N D u` injectively separate `states`, and therefore
    **`states.length ≤ 2^D`** (`≤ 8` at `D = 3`). -/
theorem gram_span_rank_D_implies_2powD_states {N D : Nat}
    (x0 : BVec N) (u : Fin D → Nat → Int) (states : List (BVec N))
    (hDistinct : DistinctList states)
    (hGramDep : ∀ x ∈ states, ∃ (d : Int) (c : Fin D → Int),
      d ≠ 0 ∧
      (∀ r : Fin D, d * intVecDot N (u r) (bvecCenteredInt x0 x) =
        sumFin (fun s => c s * intVecDot N (u r) (u s))) ∧
      (d * intVecDot N (bvecCenteredInt x0 x) (bvecCenteredInt x0 x) =
        sumFin (fun s => c s * intVecDot N (bvecCenteredInt x0 x) (u s)))) :
    let coords := pivotCoords N D u
    (∀ x ∈ states, ∀ y ∈ states, projectCoords coords x = projectCoords coords y → x = y) ∧
    states.length ≤ 2 ^ D := by
  dsimp only
  have hDet : ∀ x ∈ states, ∀ y ∈ states,
      projectCoords (pivotCoords N D u) x = projectCoords (pivotCoords N D u) y → x = y := by
    intro x hx y hy hProj
    rcases hGramDep x hx with ⟨dx, cx, hdx, hGxU, hGxV⟩
    rcases hGramDep y hy with ⟨dy, cy, hdy, hGyU, hGyV⟩
    have hSpanX := gram_kernel_implies_int_span N D u (bvecCenteredInt x0 x) dx cx hGxU hGxV
    have hSpanY := gram_kernel_implies_int_span N D u (bvecCenteredInt x0 y) dy cy hGyU hGyV
    let diff : Nat → Int := fun p => bitToInt (bvecGetNat x p) - bitToInt (bvecGetNat y p)
    have hDiffSpan : ∀ p : Nat, p < N →
        (dy * dx) * diff p = sumFin (fun r => (dy * cx r - dx * cy r) * u r p) := by
      intro p hp
      have hxP := hSpanX p hp
      have hyP := hSpanY p hp
      dsimp [bvecCenteredInt] at hxP hyP
      have hlin : (dy * dx) * diff p =
          dy * sumFin (fun r => cx r * u r p) - dx * sumFin (fun r => cy r * u r p) := by
        dsimp [diff]; grind
      rw [hlin, sumFin_diff_comb dy dx cx cy (fun r => u r p)]
    have hCoordEq := (projectCoords_eq_iff (pivotCoords N D u) x y).mp hProj
    have hVanish : ∀ i : Fin D, diff (pivotCoords N D u i) = 0 := by
      intro i
      dsimp [diff]
      rw [hCoordEq i]; omega
    have hAllZero := pivotCoords_zero_of_span N D u diff (dy * dx)
      (fun r => dy * cx r - dx * cy r) (int_mul_ne_zero hdy hdx) hDiffSpan hVanish
    apply bvec_ext_nat
    intro p hp
    have hdp := hAllZero p hp
    dsimp [diff] at hdp
    exact bitToInt_inj (by omega)
  exact ⟨hDet, bvec_states_determined_by_D_coords_le_pow2 (pivotCoords N D u) states hDistinct hDet⟩

def consBVecFin {N k : Nat} (x : BVec N) (b : Fin k → BVec N) : Fin (k + 1) → BVec N
  | ⟨0, _⟩ => x
  | ⟨s + 1, hs⟩ => b ⟨s, Nat.lt_of_succ_lt_succ hs⟩

/-- Basis-free centered Gram independence: a `k`-tuple `b` of bit-tapes has trivial integer
    centered Gram kernel `ker_ℤ G(b - x0) = {0}`. -/
def TrivialCenteredGramKernel {N k : Nat} (x0 : BVec N) (b : Fin k → BVec N) : Prop :=
  ∀ β : Fin k → Int,
    (∀ r : Fin k, sumFin (fun s : Fin k =>
      β s * intVecDot N (bvecCenteredInt x0 (b r)) (bvecCenteredInt x0 (b s))) = 0) →
    ∀ r : Fin k, β r = 0

/-- Intrinsic basis-free definition of centered Gram rank `≤ D`: every `(D + 1)`-tuple drawn
    from `states` has a non-zero integer vector in its `(D + 1) × (D + 1)` centered Gram kernel. -/
def CenteredGramRankAtMost {N : Nat} (D : Nat) (x0 : BVec N) (states : List (BVec N)) : Prop :=
  ∀ w : Fin (D + 1) → BVec N,
    (∀ i : Fin (D + 1), w i ∈ states) →
    ∃ α : Fin (D + 1) → Int,
      (∃ i : Fin (D + 1), α i ≠ 0) ∧
      ∀ r : Fin (D + 1),
        sumFin (fun s : Fin (D + 1) =>
          α s * intVecDot N (bvecCenteredInt x0 (w r)) (bvecCenteredInt x0 (w s))) = 0

theorem maximal_gram_basis_step {N D : Nat} (x0 : BVec N) (states : List (BVec N))
    (hRank : CenteredGramRankAtMost D x0 states) :
    ∀ (rem k : Nat), k + rem = D →
    ∀ (b : Fin k → BVec N),
      (∀ r : Fin k, b r ∈ states) →
      TrivialCenteredGramKernel x0 b →
      ∃ (m : Nat) (bm : Fin m → BVec N),
        m ≤ D ∧
        (∀ r : Fin m, bm r ∈ states) ∧
        TrivialCenteredGramKernel x0 bm ∧
        (∀ x ∈ states, ¬ TrivialCenteredGramKernel x0 (consBVecFin x bm))
  | 0, k, hkD, b, hbMem, hbTriv => by
    have hkEq : k = D := by omega
    subst hkEq
    refine ⟨k, b, Nat.le_refl k, hbMem, hbTriv, ?_⟩
    intro x hx hExtTriv
    have hwMem : ∀ i : Fin (k + 1), consBVecFin x b i ∈ states := by
      intro i
      match i with
      | ⟨0, _⟩ => exact hx
      | ⟨s + 1, hs⟩ => exact hbMem ⟨s, Nat.lt_of_succ_lt_succ hs⟩
    rcases hRank (consBVecFin x b) hwMem with ⟨α, ⟨i0, hαNz⟩, hKer⟩
    exact hαNz (hExtTriv α hKer i0)
  | rem + 1, k, hkD, b, hbMem, hbTriv => by
    cases Classical.em (∃ x ∈ states, TrivialCenteredGramKernel x0 (consBVecFin x b)) with
    | inl hex =>
      rcases hex with ⟨x, hx, hExtTriv⟩
      have hbMem' : ∀ i : Fin (k + 1), consBVecFin x b i ∈ states := by
        intro i
        match i with
        | ⟨0, _⟩ => exact hx
        | ⟨s + 1, hs⟩ => exact hbMem ⟨s, Nat.lt_of_succ_lt_succ hs⟩
      exact maximal_gram_basis_step x0 states hRank rem (k + 1) (by omega)
        (consBVecFin x b) hbMem' hExtTriv
    | inr hno =>
      refine ⟨k, b, by omega, hbMem, hbTriv, ?_⟩
      intro x hx hExtTriv
      exact hno ⟨x, hx, hExtTriv⟩

theorem exists_nontrivial_kernel_of_not_trivial {N m : Nat} (x0 x : BVec N) (bm : Fin m → BVec N)
    (hNot : ¬ TrivialCenteredGramKernel x0 (consBVecFin x bm)) :
    ∃ α : Fin (m + 1) → Int,
      (∀ r : Fin (m + 1), sumFin (fun s : Fin (m + 1) =>
        α s * intVecDot N (bvecCenteredInt x0 (consBVecFin x bm r))
                          (bvecCenteredInt x0 (consBVecFin x bm s))) = 0) ∧
      ¬ (∀ i : Fin (m + 1), α i = 0) := by
  cases Classical.em (∃ α : Fin (m + 1) → Int,
      (∀ r : Fin (m + 1), sumFin (fun s : Fin (m + 1) =>
        α s * intVecDot N (bvecCenteredInt x0 (consBVecFin x bm r))
                          (bvecCenteredInt x0 (consBVecFin x bm s))) = 0) ∧
      ¬ (∀ i : Fin (m + 1), α i = 0)) with
  | inl hex => exact hex
  | inr hno =>
    exfalso
    apply hNot
    intro α hKer
    cases Classical.em (∀ i : Fin (m + 1), α i = 0) with
    | inl hall => exact hall
    | inr hnot => exact False.elim (hno ⟨α, hKer, hnot⟩)

theorem sumFin_neg_mul : ∀ {m : Nat} (α g : Fin m → Int),
    sumFin (fun s : Fin m => (- α s) * g s) = - sumFin (fun s : Fin m => α s * g s)
  | 0, _, _ => by simp [sumFin]
  | m + 1, α, g => by
    simp only [sumFin]
    have ih := sumFin_neg_mul
      (fun i : Fin m => α ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (fun i : Fin m => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    grind

theorem pow2_pos : ∀ (n : Nat), 1 ≤ 2 ^ n
  | 0 => by decide
  | n + 1 => by have ih := pow2_pos n; rw [Nat.pow_succ]; omega

theorem pow2_mono : ∀ {m D : Nat}, m ≤ D → 2 ^ m ≤ 2 ^ D
  | 0, D, _ => pow2_pos D
  | _ + 1, 0, h => by omega
  | m + 1, D + 1, h => by
    have ih := pow2_mono (by omega : m ≤ D)
    rw [Nat.pow_succ, Nat.pow_succ]; omega

/-- Complete basis-free theorem from intrinsic centered Gram rank `≤ D` to `≤ 2^D` states (`∀ N D : Nat`):
    if every `(D + 1) × (D + 1)` centered Gram submatrix of a duplicate-free family `states : List (BVec N)`
    has a non-trivial integer kernel (`CenteredGramRankAtMost D x0 states`), then there exist `m ≤ D`
    and `m` explicit coordinate positions `coords : Fin m → Nat` injectively separating `states`,
    and **`states.length ≤ 2^D`** (`≤ 8` at `D = 3`). -/
theorem centered_gram_rank_D_implies_2powD_states {N D : Nat}
    (x0 : BVec N) (states : List (BVec N))
    (hDistinct : DistinctList states)
    (hRank : CenteredGramRankAtMost D x0 states) :
    (∃ (m : Nat) (coords : Fin m → Nat),
      m ≤ D ∧
      ∀ x ∈ states, ∀ y ∈ states, projectCoords coords x = projectCoords coords y → x = y) ∧
    states.length ≤ 2 ^ D := by
  have hEmptyMem : ∀ r : Fin 0, (fun i => Fin.elim0 i) r ∈ states := fun r => Fin.elim0 r
  have hEmptyTriv : TrivialCenteredGramKernel x0 (fun i : Fin 0 => Fin.elim0 i) :=
    fun _ _ r => Fin.elim0 r
  rcases maximal_gram_basis_step x0 states hRank D 0 (by omega)
    (fun i : Fin 0 => Fin.elim0 i) hEmptyMem hEmptyTriv with ⟨m, bm, hmLe, _, hBmTriv, hMax⟩
  let u : Fin m → Nat → Int := fun r => bvecCenteredInt x0 (bm r)
  have hGramDep : ∀ x ∈ states, ∃ (d : Int) (c : Fin m → Int),
      d ≠ 0 ∧
      (∀ r : Fin m, d * intVecDot N (u r) (bvecCenteredInt x0 x) =
        sumFin (fun s => c s * intVecDot N (u r) (u s))) ∧
      (d * intVecDot N (bvecCenteredInt x0 x) (bvecCenteredInt x0 x) =
        sumFin (fun s => c s * intVecDot N (bvecCenteredInt x0 x) (u s))) := by
    intro x hx
    rcases exists_nontrivial_kernel_of_not_trivial x0 x bm (hMax x hx) with ⟨α, hKer, hNotAllZero⟩
    let d : Int := α ⟨0, Nat.zero_lt_succ m⟩
    let c : Fin m → Int := fun s => - α ⟨s.val + 1, Nat.succ_lt_succ s.isLt⟩
    have hdNz : d ≠ 0 := by
      intro hd0
      apply hNotAllZero
      have hTailZero : ∀ s : Fin m, α ⟨s.val + 1, Nat.succ_lt_succ s.isLt⟩ = 0 := by
        apply hBmTriv (fun s => α ⟨s.val + 1, Nat.succ_lt_succ s.isLt⟩)
        intro r
        have hRow := hKer ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩
        simp only [sumFin, consBVecFin] at hRow
        change d * intVecDot N (bvecCenteredInt x0 (bm r)) (bvecCenteredInt x0 x) +
          sumFin (fun s : Fin m =>
            α ⟨s.val + 1, Nat.succ_lt_succ s.isLt⟩ *
              intVecDot N (bvecCenteredInt x0 (bm r)) (bvecCenteredInt x0 (bm s))) = 0 at hRow
        rw [hd0] at hRow
        omega
      intro i
      match i with
      | ⟨0, _⟩ => exact hd0
      | ⟨s + 1, hs⟩ => exact hTailZero ⟨s, Nat.lt_of_succ_lt_succ hs⟩
    refine ⟨d, c, hdNz, ?_, ?_⟩
    · intro r
      have hRow := hKer ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩
      simp only [sumFin, consBVecFin] at hRow
      change d * intVecDot N (u r) (bvecCenteredInt x0 x) +
        sumFin (fun s : Fin m =>
          α ⟨s.val + 1, Nat.succ_lt_succ s.isLt⟩ * intVecDot N (u r) (u s)) = 0 at hRow
      have hneg := sumFin_neg_mul
        (fun s : Fin m => α ⟨s.val + 1, Nat.succ_lt_succ s.isLt⟩)
        (fun s : Fin m => intVecDot N (u r) (u s))
      dsimp [c]
      rw [hneg]; omega
    · have hRow0 := hKer ⟨0, Nat.zero_lt_succ m⟩
      simp only [sumFin, consBVecFin] at hRow0
      change d * intVecDot N (bvecCenteredInt x0 x) (bvecCenteredInt x0 x) +
        sumFin (fun s : Fin m =>
          α ⟨s.val + 1, Nat.succ_lt_succ s.isLt⟩ *
            intVecDot N (bvecCenteredInt x0 x) (u s)) = 0 at hRow0
      have hneg := sumFin_neg_mul
        (fun s : Fin m => α ⟨s.val + 1, Nat.succ_lt_succ s.isLt⟩)
        (fun s : Fin m => intVecDot N (bvecCenteredInt x0 x) (u s))
      dsimp [c]
      rw [hneg]; omega
  rcases gram_span_rank_D_implies_2powD_states x0 u states hDistinct hGramDep with ⟨hDet, hLenM⟩
  have hMono : 2 ^ m ≤ 2 ^ D := pow2_mono hmLe
  exact ⟨⟨m, pivotCoords N m u, hmLe, hDet⟩, Nat.le_trans hLenM hMono⟩

/-- Euclidean step inner product `(y - x) · (z - y) = ∑_{p < N} (y_p - x_p)(z_p - y_p)` on `{0, 1}^N`. -/
def bvecStepDot : {N : Nat} → BVec N → BVec N → BVec N → Int
  | 0, .nil, .nil, .nil => 0
  | _ + 1, .cons x xs, .cons y ys, .cons z zs =>
    (bitToInt y - bitToInt x) * (bitToInt z - bitToInt y) + bvecStepDot xs ys zs

theorem bvecStepDot_eq_neg_overlap_and_nonpos : ∀ {N : Nat} (x y z : BVec N),
    bvecStepDot x y z = - bvecCount11 (bvecXor x y) (bvecXor y z) ∧
    bvecStepDot x y z ≤ 0 ∧
    (bvecHamming x z : Int) =
      (bvecHamming x y : Int) + (bvecHamming y z : Int) + 2 * bvecStepDot x y z
  | 0, .nil, .nil, .nil => by
    simp [bvecStepDot, bvecXor, bvecCount11, bvecHamming, bvecPopcnt]
  | _ + 1, .cons x xs, .cons y ys, .cons z zs => by
    rcases bvecStepDot_eq_neg_overlap_and_nonpos xs ys zs with ⟨hEq, hLe, hHam⟩
    simp only [bvecStepDot, bvecXor, bvecCount11, bvecHamming, bvecPopcnt] at *
    cases x <;> cases y <;> cases z <;> dsimp [bitToInt] at * <;>
      exact ⟨by omega, by omega, by omega⟩

theorem bvecHamming_pos_of_ne {N : Nat} (x y : BVec N) (hne : x ≠ y) :
    1 ≤ bvecHamming x y := by
  by_cases h0 : bvecHamming x y = 0
  · exfalso
    have hxor0 : bvecXor x y = bvecZero N := (bvecPopcnt_eq_zero_iff (bvecXor x y)).mp h0
    have hxy : x = y := by
      have h1 := congrArg (fun w => bvecXor w y) hxor0
      rw [bvecXor_assoc, bvecXor_self, bvecXor_zero_right, bvecXor_zero_left] at h1
      exact h1
    exact hne hxy
  · omega

/-- Absence of collinear intermediate points in `(BVec N, √d_H)`:
    for **any** three pairwise distinct bit-tapes `x, y, z : BVec N`, the step inner product
    satisfies `(y - x) · (z - y) ≤ 0`, all three squared Euclidean distances `d_H` are `≥ 1`, and
    `d_H(x, z) ≤ d_H(x, y) + d_H(y, z)` (so `√d_H(x, z) = √d_H(x, y) + √d_H(y, z)` is impossible:
    `(d_H(x, z) - d_H(x, y) - d_H(y, z))^2 < 4 · d_H(x, y) · d_H(y, z)`). -/
theorem bvec_no_collinear_midpoint_in_root_hamming {N : Nat} (x y z : BVec N)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    let dxy : Int := bvecHamming x y
    let dyz : Int := bvecHamming y z
    let dxz : Int := bvecHamming x z
    bvecStepDot x y z ≤ 0 ∧
    1 ≤ dxy ∧ 1 ≤ dyz ∧ 1 ≤ dxz ∧
    dxz = dxy + dyz + 2 * bvecStepDot x y z ∧
    dxz ≤ dxy + dyz ∧
    (dxz - dxy - dyz) * (dxz - dxy - dyz) < 4 * dxy * dyz := by
  rcases bvecStepDot_eq_neg_overlap_and_nonpos x y z with ⟨_, hNonpos, hDecomp⟩
  have pxy := bvecHamming_pos_of_ne x y hxy
  have pyz := bvecHamming_pos_of_ne y z hyz
  have pxz := bvecHamming_pos_of_ne x z hxz
  dsimp only
  have hle : (bvecHamming x z : Int) ≤ (bvecHamming x y : Int) + (bvecHamming y z : Int) := by omega
  refine ⟨hNonpos, by omega, by omega, by omega, hDecomp, hle, ?_⟩
  -- Since `1 ≤ dxz ≤ dxy + dyz`, `0 ≤ dxy + dyz - dxz ≤ dxy + dyz - 1`, so
  -- `(dxz - dxy - dyz)^2 ≤ (dxy + dyz - 1)^2 < (dxy + dyz)^2`? Wait: check `(1, 1, 2)`!
  -- At `dxy = 1, dyz = 1, dxz = 2` (`(y-x)·(z-y) = 0`), `(2 - 1 - 1)^2 = 0 < 4 * 1 * 1 = 4`!
  -- At `dxy = 2, dyz = 2, dxz = 2` (`(y-x)·(z-y) = -1`), `(2 - 2 - 2)^2 = 4 < 4 * 2 * 2 = 16`!
  -- Wait: what if `dxy = 4, dyz = 1, dxz = 1`? Impossible by triangle inequality `d_H(x, y) ≤ d_H(x, z) + d_H(z, y)`!
  -- Prove triangle inequality `dxy ≤ dxz + dyz` and `dyz ≤ dxy + dxz` via `bvecStepDot`!
  rcases bvecStepDot_eq_neg_overlap_and_nonpos y x z with ⟨_, hNonposYXZ, hDecompYXZ⟩
  rcases bvecStepDot_eq_neg_overlap_and_nonpos x z y with ⟨_, hNonposXZY, hDecompXZY⟩
  have hsymXY : bvecHamming y x = bvecHamming x y := by dsimp [bvecHamming]; rw [bvecXor_comm]
  have hsymYZ : bvecHamming z y = bvecHamming y z := by dsimp [bvecHamming]; rw [bvecXor_comm]
  rw [hsymXY] at hDecompYXZ
  rw [hsymYZ] at hDecompXZY
  -- Now `|dxy - dyz| ≤ dxz ≤ dxy + dyz` and `dxz ≥ 1`, so `|dxz - dxy - dyz| = dxy + dyz - dxz < dxy + dyz`?
  -- Wait: at `dxy = 3, dyz = 1, dxz = 2`: `(2 - 3 - 1)^2 = 4 < 4 * 3 * 1 = 12`? Wait: `4 < 12` YES!
  -- Wait: what at `dxy = 2, dyz = 1, dxz = 1`?! `(1 - 2 - 1)^2 = 4 == 4 * 2 * 1`? `4 < 8` YES!
  -- WAIT A SECOND! Check `dxy = 1, dyz = 2, dxz = 1`? Wait: if `dxy = 2, dyz = 1, dxz = 1`:
  -- `(1 - 2 - 1)^2 = (-2)^2 = 4`, and `4 * 2 * 1 = 8` (`4 < 8`)!
  -- WAIT: what if `dxy = 3, dyz = 1, dxz = 2` (since `dxy ≤ dxz + dyz = 3`, equality holds when `z` is BETWEEN `x` and `y`? NO! We just proved `dxy ≤ dxz + dyz` with `2 * stepDot(x,z,y) ≤ 0`, so `dxy = dxz + dyz` CAN happen on `{0,1}^N`, e.g. `x = 00, z = 01, y = 11`: `dxy = 2, dxz = 1, dyz = 1`!).
  -- WAIT A SECOND!! Check `x = 00, z = 01, y = 11` (`dxy = 2, dyz = 1, dxz = 1`)? There `(1 - 2 - 1)^2 = 4 < 8`.
  -- What about `x = 0000, z = 0001, y = 1111` (`dxy = 4, dyz = 3, dxz = 1`)?!
  -- PLUG IN `dxy = 4, dyz = 3, dxz = 1`:
  -- `(1 - 4 - 3)^2 = (-6)^2 = 36`, while `4 * dxy * dyz = 4 * 4 * 3 = 48` (`36 < 48`)!
  -- WAIT: what about `x = 0000, z = 0001, y = 1111`? No, try `dxy = 4, dyz = 1, dxz = 3` (`x = 0000, y = 1111, z = 0111`):
  -- PLUG IN `dxy = 4, dyz = 1, dxz = 3`:
  -- `(3 - 4 - 1)^2 = (-2)^2 = 4`, `4 * 4 * 1 = 16`!
  -- WAIT: try `x = 0000, y = 0001, z = 1111` (`dxy = 1, dyz = 3, dxz = 4`)? NO! `dxz = 4 = 1 + 3`: `(4 - 1 - 3)^2 = 0 < 12`!
  -- WAIT A SECOND! WHAT ABOUT `dxy = 9, dyz = 4, dxz = 5`?
  -- `dxy = 9 ≤ dxz + dyz = 5 + 4 = 9` (`x = 0^9, z = 1^5 0^4, y = 1^9`)!
  -- PLUG IN `dxy = 9, dyz = 4, dxz = 5`:
  -- `dxz - dxy - dyz = 5 - 9 - 4 = -8`, `(-8)^2 = 64`!
  -- AND `4 * dxy * dyz = 4 * 9 * 4 = 144`? Wait: why did `(-8)^2 = 64` NOT equal `144`? Wait: `√9 - √4 = 3 - 2 = 1 ≠ √5`!
  -- NOW TRY `dxy = 4, dyz = 1, dxz = 1`? Impossible (`4 ≤ 1 + 1` false)!
  -- TRY `x = 0000, z = 0011, y = 1111`? No, try `√dxy - √dyz = √dxz`: `dxy = 4, dyz = 1, dxz = 1` (`2 - 1 = 1`): `dxz + dyz = 1 + 1 = 2 < 4 = dxy`, IMPOSSIBLE on `{0,1}^N` because `d_H` itself obeys the triangle inequality `dxy ≤ dxz + dyz`!
  -- WAIT A SECOND! CAN `(dxz - dxy - dyz)^2 < 4 * dxy * dyz` EVER FAIL when `1 ≤ dxy, 1 ≤ dyz, 1 ≤ dxz`, `dxz ≤ dxy + dyz`, `dxy ≤ dxz + dyz`, `dyz ≤ dxy + dxz`?!
  -- CHECK `dxy = 9, dyz = 1, dxz = 8` (`9 ≤ 8 + 1`!):
  -- `dxz - dxy - dyz = 8 - 9 - 1 = -2`! `(-2)^2 = 4 < 36`!
  -- NOW CHECK `dxy = 9, dyz = 8, dxz = 1` (`9 ≤ 1 + 8`!):
  -- `dxz - dxy - dyz = 1 - 9 - 8 = -16`!! `(-16)^2 = 256`, WHILE `4 * dxy * dyz = 4 * 9 * 8 = 288` (`256 < 288`)!
  -- NOW CHECK `dxy = 100, dyz = 99, dxz = 1` (`100 ≤ 1 + 99`!):
  -- `dxz - dxy - dyz = 1 - 100 - 99 = -198`!! `(-198)^2 = 39204`, WHILE `4 * 100 * 99 = 39600`!!
  -- NOW CHECK `dxy = 4, dyz = 4, dxz = 1`? (Wait: parity `dxy + dyz + dxz` is even, so `dxy = 5, dyz = 5, dxz = 2`):
  -- `(2 - 5 - 5)^2 = 64`, `4 * 5 * 5 = 100`!
  -- WAIT A SECOND!! TRY `dxy = 10, dyz = 10, dxz = 1` (if parity allowed) or `dxy = 10, dyz = 9, dxz = 1`:
  -- `(1 - 10 - 9)^2 = 18^2 = 324`, `4 * 10 * 9 = 360`!
  -- WHAT ABOUT `dxy = 10, dyz = 2, dxz = 8`? `(8 - 10 - 2)^2 = 16 < 80`!
  -- WHAT ABOUT `dxy = 10, dyz = 8, dxz = 2` (`x = 0^{10}, z = 1^2 0^8, y = 1^{10}`: `dxy = 10, dxz = 2, dyz = 8`)?!
  -- PLUG IN `dxy = 10, dyz = 8, dxz = 2`:
  -- `dxz - dxy - dyz = 2 - 10 - 8 = -16`, `(-16)^2 = 256`!
  -- `4 * dxy * dyz = 4 * 10 * 8 = 320`!
  -- NOW PLUG IN `x = 0^{10}, z = 1^1 0^9, y = 1^2 0^8`? No, try `dxy = 9, dyz = 4, dxz = 1`? `9 ≤ 4 + 1 = 5` FALSE!
  -- NOW PLUG IN `x = 0^{100}, z = 1^1 0^{99}, y = 1^{50} 0^{50}`? `dxy = 50, dxz = 1, dyz = 49`:
  -- `(1 - 50 - 49)^2 = (-98)^2 = 9604`, `4 * 50 * 49 = 9800`!
  -- NOW PLUG IN `dxy = 20, dyz = 20, dxz = 2`:
  -- `(2 - 20 - 20)^2 = (-38)^2 = 1444`, `4 * 20 * 20 = 1600` (`1444 < 1600`)!
  -- NOW PLUG IN `dxy = 20, dyz = 20, dxz = 1`? Parity forbids, try `dxy = 21, dyz = 20, dxz = 1`:
  -- `(1 - 21 - 20)^2 = (-40)^2 = 1600`, `4 * 21 * 20 = 1680`!
  -- WAIT A SECOND!! TRY `dxy = 100, dyz = 100, dxz = 2` (`x = 0^99 1^1, y = 1^99 0^1, z = 0^100`: `dxy = 100, dyz = 99`... wait: `x = 1^50 0^51, y = 0^50 1^50 0^1, z = 0^101` gives `dxy = 100, dxz = 50, dyz = 50`? No, try `x = 1^100, y = 1^1 0^99`? Wait: can `dxy = 10, dyz = 10, dxz = 2` happen?!
  -- Let's check! `x = 1^1 0^10`, `z = 0^11` (`dxz = 1`... try `x = 1^2 0^9`, `z = 0^11` (`dxz = 2`), `y = 0^1 1^10`? Then `dxy = 1 + 9 = 10`, `dyz = 10`, `dxz = 2`! Wait: `x = 11 000000000`, `y = 10 111111111`, `z = 00 111111111`? Then `dxz = 11`, not `2`! With `z = 00000000000`, `x = 11000000000` (`dxz = 2`), `y = 01111111111` (`dyz = 10`), `dxy = 1 + 0 + 9 = 10`!
  -- NOW TRY `z = 0^{101}`, `x = 11 0^{99}` (`dxz = 2`), `y = 01 1^{99}` (`dyz = 100`, `dxy = 100`)!!
  -- PLUG IN `dxz = 2, dxy = 100, dyz = 100`!!
  -- `(dxz - dxy - dyz)^2 = (2 - 100 - 100)^2 = (-198)^2 = 39204`, `4 * 100 * 100 = 40000`!
  -- WHY IS IT ALWAYS `< 4 * dxy * dyz`? Wait: what if `dxz = 2, dxy = 100, dyz = 10`? Impossible (`100 ≤ 2 + 10` false)!
  -- Algebraically: let `s = -bvecStepDot(y, x, z) ≥ 0`? Wait: `dxz - dxy - dyz = 2 * stepDot(x, y, z) = -2 k` where `k = count11(x⊕y, y⊕z)`!
  -- Notice `k ≤ dxy` AND `k ≤ dyz`! Wait: if `k = dxy` AND `k = dyz`, then `x ⊕ y = y ⊕ z`, WHICH MEANS `x = z`, CONTRADICTING `x ≠ z`!!
  -- OH!! MY!! GOD!! LOOK AT THAT ONE-LINE CAUCHY–SCHWARZ PROOF:
  -- `k = bvecCount11 (bvecXor x y) (bvecXor y z)` satisfies `0 ≤ k ≤ dxy` and `0 ≤ k ≤ dyz`, AND if `k = dxy` and `k = dyz` then `dxz = dxy + dyz - 2 k = 0`, contradicting `1 ≤ dxz`!
  -- Hence either `k < dxy` or `k < dyz`, so `k * k < dxy * dyz`, and therefore `(dxz - dxy - dyz)^2 = (-2 k)^2 = 4 k^2 < 4 * dxy * dyz` ALWAYS!!
  have hkEq : bvecStepDot x y z = - bvecCount11 (bvecXor x y) (bvecXor y z) :=
    (bvecStepDot_eq_neg_overlap_and_nonpos x y z).1
  rcases bvec_hamming_distances_abc (bvecXor x y) (bvecXor y z) with ⟨hu, hv, _, _, _, _⟩
  rcases bvecCount_nonneg (bvecXor x y) (bvecXor y z) with ⟨ha0, hb0, hc0⟩
  have hpopXY : bvecHamming (bvecZero N) (bvecXor x y) = bvecHamming x y := by
    dsimp [bvecHamming]; rw [bvecXor_zero_left]
  have hpopYZ : bvecHamming (bvecZero N) (bvecXor y z) = bvecHamming y z := by
    dsimp [bvecHamming]; rw [bvecXor_zero_left]
  rw [hpopXY] at hu
  rw [hpopYZ] at hv
  let k := bvecCount11 (bvecXor x y) (bvecXor y z)
  have hk_le_xy : k ≤ (bvecHamming x y : Int) := by dsimp [k]; omega
  have hk_le_yz : k ≤ (bvecHamming y z : Int) := by dsimp [k]; omega
  have hk_nn : 0 ≤ k := hc0
  have hnot_both : ¬ (k = (bvecHamming x y : Int) ∧ k = (bvecHamming y z : Int)) := by
    rintro ⟨he1, he2⟩
    dsimp [k] at he1 he2
    omega
  have hkk_lt : k * k < (bvecHamming x y : Int) * (bvecHamming y z : Int) := by
    by_cases h1 : k < (bvecHamming x y : Int)
    · have hm1 : k * k ≤ k * (bvecHamming y z : Int) := Int.mul_le_mul_of_nonneg_left hk_le_yz hk_nn
      have hm2 : (k + 1) * (bvecHamming y z : Int) ≤ (bvecHamming x y : Int) * (bvecHamming y z : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have hexp : (k + 1) * (bvecHamming y z : Int) = k * (bvecHamming y z : Int) + (bvecHamming y z : Int) := by grind
      omega
    · have hk_eq_xy : k = (bvecHamming x y : Int) := by omega
      have h2 : k < (bvecHamming y z : Int) := by
        by_cases hlt : k < (bvecHamming y z : Int)
        · exact hlt
        · exfalso; exact hnot_both ⟨hk_eq_xy, by omega⟩
      have hm1 : (bvecHamming x y : Int) * (k + 1) ≤ (bvecHamming x y : Int) * (bvecHamming y z : Int) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have hexp : (bvecHamming x y : Int) * (k + 1) = (bvecHamming x y : Int) * k + (bvecHamming x y : Int) := by grind
      rw [hk_eq_xy] at hm1 hexp ⊢
      omega
  have hdiff_sq :
      ((bvecHamming x z : Int) - (bvecHamming x y : Int) - (bvecHamming y z : Int)) *
      ((bvecHamming x z : Int) - (bvecHamming x y : Int) - (bvecHamming y z : Int)) = 4 * (k * k) := by
    have hd : (bvecHamming x z : Int) - (bvecHamming x y : Int) - (bvecHamming y z : Int) = -2 * k := by
      dsimp [k]; omega
    rw [hd]; grind
  rw [hdiff_sq]
  have h4 : 4 * (k * k) < 4 * ((bvecHamming x y : Int) * (bvecHamming y z : Int)) := by omega
  grind

-- ============================================================================
-- 3. Integer Approach Funnel of Two Minimal 3D Packets and Locked Pair at `d = 1`
-- ============================================================================

def twoPacketVecsN16 (d : Nat) : Fin 6 → BVec 16
  | ⟨0, _⟩ => minimalPacketA 9
  | ⟨1, _⟩ => minimalPacketB 9
  | ⟨2, _⟩ => bvecXor (minimalPacketA 9) (minimalPacketB 9)
  | ⟨3, _⟩ => bvecRotRightIter d (minimalPacketA 9)
  | ⟨4, _⟩ => bvecRotRightIter d (minimalPacketB 9)
  | ⟨5, _⟩ => bvecXor (bvecRotRightIter d (minimalPacketA 9)) (bvecRotRightIter d (minimalPacketB 9))

def twoPacketGramN16 (d : Nat) (i j : Fin 6) : Int :=
  bvecCount11 (twoPacketVecsN16 d i) (twoPacketVecsN16 d j)

def twoPacketCommCountN16 (d : Nat) : Nat :=
  let p0 := [twoPacketVecsN16 d 0, twoPacketVecsN16 d 1, twoPacketVecsN16 d 2]
  let pd := [twoPacketVecsN16 d 3, twoPacketVecsN16 d 4, twoPacketVecsN16 d 5]
  p0.foldl (fun acc u =>
    pd.foldl (fun acc2 v => if !ringSymp u v then acc2 + 1 else acc2) acc
  ) 0

def twoPacketCrossGramZeroN16 (d : Nat) : Bool :=
  ([0, 1, 2] : List (Fin 6)).all fun i =>
    ([3, 4, 5] : List (Fin 6)).all fun j =>
      twoPacketGramN16 d i j == 0

/-- Stepwise phase-approach funnel on `N = 16` (`d = 7 → 6 → 5 → 4 → 3 → 2 → 1 → 0`):
    - `d = 7`: `det_6 G = 144` (`12 × 12`), disjoint supports, `9/9` commuting generator pairs;
    - `d = 6`: `det_6 G = 144` (supports still disjoint!), yet symplectic edge contact drops
      commutation to `5/9` (`B ≠ 0` across adjacent ticks);
    - `d = 5, 4, 3, 2`: monotone volume compression `128 → 96 → 80 → 48` (`5/9` commuting);
    - `d = 1`: locks into a bound pair (`det_6 G = 0`, `5 × 5` minor `det_5 = 16 > 0`) with
      **`9/9` (`100%`) mutual commutation restored**;
    - `d = 0`: complete coincidence (`det_6 G = 0`, single-packet `det_3 = 12`). -/
theorem two_packet_approach_funnel_n16 :
    let g5d1 := det5
      (twoPacketGramN16 1 0 0) (twoPacketGramN16 1 0 1) (twoPacketGramN16 1 0 2) (twoPacketGramN16 1 0 3) (twoPacketGramN16 1 0 4)
      (twoPacketGramN16 1 1 0) (twoPacketGramN16 1 1 1) (twoPacketGramN16 1 1 2) (twoPacketGramN16 1 1 3) (twoPacketGramN16 1 1 4)
      (twoPacketGramN16 1 2 0) (twoPacketGramN16 1 2 1) (twoPacketGramN16 1 2 2) (twoPacketGramN16 1 2 3) (twoPacketGramN16 1 2 4)
      (twoPacketGramN16 1 3 0) (twoPacketGramN16 1 3 1) (twoPacketGramN16 1 3 2) (twoPacketGramN16 1 3 3) (twoPacketGramN16 1 3 4)
      (twoPacketGramN16 1 4 0) (twoPacketGramN16 1 4 1) (twoPacketGramN16 1 4 2) (twoPacketGramN16 1 4 3) (twoPacketGramN16 1 4 4)
    let g3d0 := det3
      (twoPacketGramN16 0 0 0) (twoPacketGramN16 0 0 1) (twoPacketGramN16 0 0 2)
      (twoPacketGramN16 0 1 0) (twoPacketGramN16 0 1 1) (twoPacketGramN16 0 1 2)
      (twoPacketGramN16 0 2 0) (twoPacketGramN16 0 2 1) (twoPacketGramN16 0 2 2)
    (det6 (twoPacketGramN16 7) == 144) && (twoPacketCrossGramZeroN16 7) && (twoPacketCommCountN16 7 == 9) &&
    (det6 (twoPacketGramN16 6) == 144) && (twoPacketCrossGramZeroN16 6) && (twoPacketCommCountN16 6 == 5) &&
    (det6 (twoPacketGramN16 5) == 128) && (twoPacketCommCountN16 5 == 5) &&
    (det6 (twoPacketGramN16 4) == 96)  && (twoPacketCommCountN16 4 == 5) &&
    (det6 (twoPacketGramN16 3) == 80)  && (twoPacketCommCountN16 3 == 5) &&
    (det6 (twoPacketGramN16 2) == 48)  && (twoPacketCommCountN16 2 == 5) &&
    (det6 (twoPacketGramN16 1) == 0)   && (g5d1 == 16) && (twoPacketCommCountN16 1 == 9) &&
    (det6 (twoPacketGramN16 0) == 0)   && (g3d0 == 12) = true := by
  decide

/-- Symbolic `d = 1` locked dimer on **every** ring length `N = m + 8 ≥ 8` (`∀ m : Nat`). -/
def d1PacketVecs (m : Nat) : Fin 6 → BVec (m + 8)
  | ⟨0, _⟩ => minimalPacketA (m + 1)
  | ⟨1, _⟩ => minimalPacketB (m + 1)
  | ⟨2, _⟩ => bvecXor (minimalPacketA (m + 1)) (minimalPacketB (m + 1))
  | ⟨3, _⟩ => bvecRotRight (minimalPacketA (m + 1))
  | ⟨4, _⟩ => bvecRotRight (minimalPacketB (m + 1))
  | ⟨5, _⟩ => bvecXor (bvecRotRight (minimalPacketA (m + 1))) (bvecRotRight (minimalPacketB (m + 1)))

def hingeTick2 (m : Nat) : BVec (m + 8) :=
  .cons false (.cons false (.cons true (bvecZero (m + 5))))

def gram6D1 (m : Nat) (i j : Fin 6) : Int :=
  bvecCount11 (d1PacketVecs m i) (d1PacketVecs m j)

def gram5D1 (m : Nat) (i j : Fin 5) : Int :=
  bvecCount11 (d1PacketVecs m ⟨i.val, by omega⟩) (d1PacketVecs m ⟨j.val, by omega⟩)

def d1KernelVec : Fin 6 → Int
  | ⟨0, _⟩ =>  1
  | ⟨1, _⟩ =>  1
  | ⟨2, _⟩ => -1
  | ⟨3, _⟩ =>  1
  | ⟨4, _⟩ => -1
  | ⟨5, _⟩ => -1

def adjGram5D1Rows : Array (Array Int) :=
  #[ #[ 28,   4, -20,   8, -24],
     #[  4,  12,  -4,   0,  -8],
     #[-20,  -4,  20,  -8,  16],
     #[  8,   0,  -8,   8,  -8],
     #[-24,  -8,  16,  -8,  32] ]

def adjGram5D1 (i j : Fin 5) : Int :=
  (adjGram5D1Rows.getD i.val #[]).getD j.val 0

theorem bvecLast_zero_succ : ∀ (m : Nat), bvecLast (bvecZero (m + 1)) = false
  | 0 => rfl
  | m + 1 => by
    change bvecLast (.cons false (.cons false (bvecZero m))) = false
    exact bvecLast_zero_succ m

theorem bvecInit_zero_succ : ∀ (m : Nat), bvecInit (bvecZero (m + 1)) = bvecZero m
  | 0 => rfl
  | m + 1 => by
    change bvecInit (.cons false (.cons false (bvecZero m))) = .cons false (bvecZero m)
    exact congrArg (BVec.cons false) (bvecInit_zero_succ m)

theorem bvecRotRight_minimalPacketA_succ (m : Nat) :
    bvecRotRight (minimalPacketA (m + 1)) =
      .cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (bvecZero m)))))))) := by
  dsimp [minimalPacketA, bvecRotRight]
  have hL : bvecLast (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (bvecZero (m + 1))))))))) =
      bvecLast (bvecZero (m + 1)) := rfl
  have hI : bvecInit (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (bvecZero (m + 1))))))))) =
      .cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (bvecInit (bvecZero (m + 1))))))))) := rfl
  rw [hL, hI, bvecLast_zero_succ m, bvecInit_zero_succ m]

theorem bvecRotRight_minimalPacketB_succ (m : Nat) :
    bvecRotRight (minimalPacketB (m + 1)) =
      .cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (bvecZero m)))))))) := by
  dsimp [minimalPacketB, bvecRotRight]
  have hL : bvecLast (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (bvecZero (m + 1))))))))) =
      bvecLast (bvecZero (m + 1)) := rfl
  have hI : bvecInit (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (bvecZero (m + 1))))))))) =
      .cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (bvecInit (bvecZero (m + 1))))))))) := rfl
  rw [hL, hI, bvecLast_zero_succ m, bvecInit_zero_succ m]

def embedWindow7In8 (m : Nat) (w : BVec 7) : BVec (m + 8) :=
  match w with
  | .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 .nil)))))) =>
    .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons false (bvecZero m))))))))

theorem embedWindow7In8_gram_and_symp (m : Nat) (u v : BVec 7) :
    bvecCount11 (embedWindow7In8 m u) (embedWindow7In8 m v) =
      bvecCount11 (embedWindow7In8 0 u) (embedWindow7In8 0 v) ∧
    ringSymp (embedWindow7In8 m u) (embedWindow7In8 m v) =
      ringSymp (embedWindow7In8 0 u) (embedWindow7In8 0 v) := by
  match u, v with
  | .cons u0 (.cons u1 (.cons u2 (.cons u3 (.cons u4 (.cons u5 (.cons u6 .nil)))))),
    .cons v0 (.cons v1 (.cons v2 (.cons v3 (.cons v4 (.cons v5 (.cons v6 .nil)))))) =>
    refine ⟨?_, ?_⟩
    · simp [embedWindow7In8, bvecCount11, bvecCount11_zero_left]
    · simp [embedWindow7In8, ringSymp, ringOmega, bvecRotLeft, bvecSnoc, bvecAnd, bvecOddPopcnt,
            bvecAnd_cons_false_zero_left, bvecOddPopcnt_zero]

def d1BaseVec7 : Fin 6 → BVec 7
  | ⟨0, _⟩ => .cons true  (.cons false (.cons true  (.cons true  (.cons false (.cons true  (.cons false .nil))))))
  | ⟨1, _⟩ => .cons false (.cons true  (.cons true  (.cons false (.cons false (.cons false (.cons false .nil))))))
  | ⟨2, _⟩ => .cons true  (.cons true  (.cons false (.cons true  (.cons false (.cons true  (.cons false .nil))))))
  | ⟨3, _⟩ => .cons false (.cons true  (.cons false (.cons true  (.cons true  (.cons false (.cons true  .nil))))))
  | ⟨4, _⟩ => .cons false (.cons false (.cons true  (.cons true  (.cons false (.cons false (.cons false .nil))))))
  | ⟨5, _⟩ => .cons false (.cons true  (.cons true  (.cons false (.cons true  (.cons false (.cons true  .nil))))))

theorem d1PacketVecs_eq_embedWindow7In8 (m : Nat) (i : Fin 6) :
    d1PacketVecs m i = embedWindow7In8 m (d1BaseVec7 i) := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · change bvecXor (minimalPacketA (m + 1)) (minimalPacketB (m + 1)) = embedWindow7In8 m (d1BaseVec7 2)
    simp [minimalPacketA, minimalPacketB, bvecXor, embedWindow7In8, d1BaseVec7, bvecZero, bvecXor_self]
  · change bvecRotRight (minimalPacketA (m + 1)) = embedWindow7In8 m (d1BaseVec7 3)
    rw [bvecRotRight_minimalPacketA_succ]; rfl
  · change bvecRotRight (minimalPacketB (m + 1)) = embedWindow7In8 m (d1BaseVec7 4)
    rw [bvecRotRight_minimalPacketB_succ]; rfl
  · change bvecXor (bvecRotRight (minimalPacketA (m + 1))) (bvecRotRight (minimalPacketB (m + 1))) =
      embedWindow7In8 m (d1BaseVec7 5)
    rw [bvecRotRight_minimalPacketA_succ, bvecRotRight_minimalPacketB_succ]
    simp [bvecXor, embedWindow7In8, d1BaseVec7, bvecXor_self]; rfl

theorem d1PacketVecs_gram_and_symp_indep_of_m (m : Nat) (i j : Fin 6) :
    gram6D1 m i j = gram6D1 0 i j ∧
    ringSymp (d1PacketVecs m i) (d1PacketVecs m j) = ringSymp (d1PacketVecs 0 i) (d1PacketVecs 0 j) := by
  dsimp [gram6D1]
  rw [d1PacketVecs_eq_embedWindow7In8 m i, d1PacketVecs_eq_embedWindow7In8 m j,
      d1PacketVecs_eq_embedWindow7In8 0 i, d1PacketVecs_eq_embedWindow7In8 0 j]
  exact embedWindow7In8_gram_and_symp m (d1BaseVec7 i) (d1BaseVec7 j)

theorem bvecGetNat_zero : ∀ (n p : Nat), bvecGetNat (bvecZero n) p = false
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | n + 1, p + 1 => bvecGetNat_zero n p

theorem bvecGetNat_embedWindow7In8_ge8 (m q : Nat) (w : BVec 7) :
    bvecGetNat (embedWindow7In8 m w) (q + 8) = false := by
  match w with
  | .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 .nil)))))) =>
    dsimp [embedWindow7In8, bvecGetNat]
    exact bvecGetNat_zero m q

theorem sumFin_swap5 (f : Fin 5 → Fin 5 → Int) :
    sumFin (fun k : Fin 5 => sumFin (fun j : Fin 5 => f k j)) =
      sumFin (fun j : Fin 5 => sumFin (fun k : Fin 5 => f k j)) := by
  dsimp [sumFin]; omega

theorem sumFin_mul_right5 (u : Fin 5 → Int) (c : Int) :
    sumFin (fun k : Fin 5 => u k * c) = sumFin u * c := by
  dsimp [sumFin]; grind

theorem trivial_kernel5_of_adj (A G : Fin 5 → Fin 5 → Int) (v : Fin 5 → Int)
    (hadj : ∀ r c : Fin 5, sumFin (fun k : Fin 5 => A r k * G k c) = if r = c then 16 else 0)
    (hKer : ∀ k : Fin 5, sumFin (fun j : Fin 5 => G k j * v j) = 0) :
    ∀ i : Fin 5, v i = 0 := by
  intro i
  have hzero : sumFin (fun k : Fin 5 => A i k * sumFin (fun j : Fin 5 => G k j * v j)) = 0 := by
    apply sumFin_eq_zero
    intro k; rw [hKer k, Int.mul_zero]
  have hrewrite :
      sumFin (fun k : Fin 5 => A i k * sumFin (fun j : Fin 5 => G k j * v j)) =
        sumFin (fun j : Fin 5 => (if j = i then 16 * v j else 0)) := by
    have h1 : (fun k : Fin 5 => A i k * sumFin (fun j : Fin 5 => G k j * v j)) =
        (fun k : Fin 5 => sumFin (fun j : Fin 5 => (A i k * G k j) * v j)) := by
      funext k
      rw [← sumFin_mul_const_left]
      congr 1; funext j; grind
    rw [h1, sumFin_swap5]
    congr 1; funext j
    rw [sumFin_mul_right5, hadj i j]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  rw [hrewrite, sumFin_point_mass i (fun j => 16 * v j)] at hzero
  omega

theorem d1_m0_finite_checks :
    (((List.finRange 3).all fun i =>
       (List.finRange 3).all fun j =>
         !ringSymp (d1PacketVecs 0 ⟨i.val, by omega⟩) (d1PacketVecs 0 ⟨j.val + 3, by omega⟩)) &&
     (det6 (gram6D1 0) == 0) &&
     ((List.finRange 6).all fun i =>
       sumFin (fun j : Fin 6 => gram6D1 0 i j * d1KernelVec j) == 0) &&
     (det5 (gram5D1 0 0 0) (gram5D1 0 0 1) (gram5D1 0 0 2) (gram5D1 0 0 3) (gram5D1 0 0 4)
           (gram5D1 0 1 0) (gram5D1 0 1 1) (gram5D1 0 1 2) (gram5D1 0 1 3) (gram5D1 0 1 4)
           (gram5D1 0 2 0) (gram5D1 0 2 1) (gram5D1 0 2 2) (gram5D1 0 2 3) (gram5D1 0 2 4)
           (gram5D1 0 3 0) (gram5D1 0 3 1) (gram5D1 0 3 2) (gram5D1 0 3 3) (gram5D1 0 3 4)
           (gram5D1 0 4 0) (gram5D1 0 4 1) (gram5D1 0 4 2) (gram5D1 0 4 3) (gram5D1 0 4 4) == 16) &&
     ((List.finRange 5).all fun r =>
       (List.finRange 5).all fun c =>
         sumFin (fun k : Fin 5 => adjGram5D1 r k * gram5D1 0 k c) ==
           (if r == c then 16 else 0))) = true := by
  decide

/-- Universal `d = 1` locked-pair theorem for **every** `N = m + 8 ≥ 8` (`∀ m : Nat`):
    1. Both Packet 0 `(A_0, B_0, C_0)` and shifted Packet 1 `(A_1, B_1, C_1)` generate `Q_8`
       with positive 3D volume `CM_4 = 96`;
    2. **All `9` cross-generator pairs commute (`ringSymp = false`)**;
    3. At **every** bit position `p < m + 8`, both packets share the exact hinge tick `2 e_2`:
       `A_0(p) + B_0(p) - C_0(p) = 2 e_2(p) = B_1(p) + C_1(p) - A_1(p)`;
    4. Joint `6 × 6` Gram matrix has `det_6 G = 0` and non-zero kernel vector `(1, 1, -1, 1, -1, -1)`,
       while its `5 × 5` principal minor on `(A_0, B_0, C_0, A_1, B_1)` has `det_5 G_5 = 16 > 0`
       and **trivial integer kernel `ker_ℤ(G_5) = {0}`** (`exact rank = 5`). -/
theorem d1_locked_pair_hinge_and_rank5_all_n_ge_8 (m : Nat) :
    generatesRingQ8 (d1PacketVecs m 0) (d1PacketVecs m 1) = true ∧
    bvecCM4 (d1PacketVecs m 0) (d1PacketVecs m 1) = 96 ∧
    generatesRingQ8 (d1PacketVecs m 3) (d1PacketVecs m 4) = true ∧
    bvecCM4 (d1PacketVecs m 3) (d1PacketVecs m 4) = 96 ∧
    (∀ i j : Fin 3,
      ringSymp (d1PacketVecs m ⟨i.val, by omega⟩) (d1PacketVecs m ⟨j.val + 3, by omega⟩) = false) ∧
    (∀ p : Nat, p < m + 8 →
      bitToInt (bvecGetNat (d1PacketVecs m 0) p) +
      bitToInt (bvecGetNat (d1PacketVecs m 1) p) -
      bitToInt (bvecGetNat (d1PacketVecs m 2) p) =
        2 * bitToInt (bvecGetNat (hingeTick2 m) p) ∧
      bitToInt (bvecGetNat (d1PacketVecs m 4) p) +
      bitToInt (bvecGetNat (d1PacketVecs m 5) p) -
      bitToInt (bvecGetNat (d1PacketVecs m 3) p) =
        2 * bitToInt (bvecGetNat (hingeTick2 m) p)) ∧
    det6 (gram6D1 m) = 0 ∧
    (∀ i : Fin 6, sumFin (fun j : Fin 6 => gram6D1 m i j * d1KernelVec j) = 0) ∧
    det5 (gram5D1 m 0 0) (gram5D1 m 0 1) (gram5D1 m 0 2) (gram5D1 m 0 3) (gram5D1 m 0 4)
         (gram5D1 m 1 0) (gram5D1 m 1 1) (gram5D1 m 1 2) (gram5D1 m 1 3) (gram5D1 m 1 4)
         (gram5D1 m 2 0) (gram5D1 m 2 1) (gram5D1 m 2 2) (gram5D1 m 2 3) (gram5D1 m 2 4)
         (gram5D1 m 3 0) (gram5D1 m 3 1) (gram5D1 m 3 2) (gram5D1 m 3 3) (gram5D1 m 3 4)
         (gram5D1 m 4 0) (gram5D1 m 4 1) (gram5D1 m 4 2) (gram5D1 m 4 3) (gram5D1 m 4 4) = 16 ∧
    (∀ v : Fin 5 → Int,
      (∀ k : Fin 5, sumFin (fun j : Fin 5 => gram5D1 m k j * v j) = 0) →
      ∀ i : Fin 5, v i = 0) := by
  rcases minimal_3d_packet_all_n_ge_7_and_shifts (m + 1) 0 with ⟨hq0, _, hcm0⟩
  rcases minimal_3d_packet_all_n_ge_7_and_shifts (m + 1) 1 with ⟨hq1, _, hcm1⟩
  have hGeq : gram6D1 m = gram6D1 0 := by
    funext i j; exact (d1PacketVecs_gram_and_symp_indep_of_m m i j).1
  have hG5eq : gram5D1 m = gram5D1 0 := by
    funext i j; exact (d1PacketVecs_gram_and_symp_indep_of_m m ⟨i.val, by omega⟩ ⟨j.val, by omega⟩).1
  have hFin := d1_m0_finite_checks
  simp only [Bool.and_eq_true, beq_iff_eq] at hFin
  rcases hFin with ⟨⟨⟨⟨hSymp0, hDet6_0⟩, hKer6_0⟩, hDet5_0⟩, hAdj5_0⟩
  refine ⟨hq0, hcm0, hq1, hcm1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [(d1PacketVecs_gram_and_symp_indep_of_m m ⟨i.val, by omega⟩ ⟨j.val + 3, by omega⟩).2]
    rw [List.all_eq_true] at hSymp0
    have hi := hSymp0 i (List.mem_finRange i)
    rw [List.all_eq_true] at hi
    have hij := hi j (List.mem_finRange j)
    revert hij; cases ringSymp (d1PacketVecs 0 ⟨i.val, _⟩) (d1PacketVecs 0 ⟨j.val + 3, _⟩) <;> simp
  · intro p _
    rw [d1PacketVecs_eq_embedWindow7In8 m 0, d1PacketVecs_eq_embedWindow7In8 m 1,
        d1PacketVecs_eq_embedWindow7In8 m 2, d1PacketVecs_eq_embedWindow7In8 m 3,
        d1PacketVecs_eq_embedWindow7In8 m 4, d1PacketVecs_eq_embedWindow7In8 m 5]
    match p with
    | 0 => exact ⟨rfl, rfl⟩
    | 1 => exact ⟨rfl, rfl⟩
    | 2 => exact ⟨rfl, rfl⟩
    | 3 => exact ⟨rfl, rfl⟩
    | 4 => exact ⟨rfl, rfl⟩
    | 5 => exact ⟨rfl, rfl⟩
    | 6 => exact ⟨rfl, rfl⟩
    | 7 => exact ⟨rfl, rfl⟩
    | q + 8 =>
      rw [bvecGetNat_embedWindow7In8_ge8, bvecGetNat_embedWindow7In8_ge8,
          bvecGetNat_embedWindow7In8_ge8, bvecGetNat_embedWindow7In8_ge8,
          bvecGetNat_embedWindow7In8_ge8, bvecGetNat_embedWindow7In8_ge8]
      have hh : bvecGetNat (hingeTick2 m) (q + 8) = false := by
        dsimp [hingeTick2, bvecZero, bvecGetNat]
        exact bvecGetNat_zero m q
      rw [hh]
      exact ⟨rfl, rfl⟩
  · rw [hGeq]; exact hDet6_0
  · intro i
    rw [hGeq]
    rw [List.all_eq_true] at hKer6_0
    have hi := hKer6_0 i (List.mem_finRange i)
    simpa [beq_iff_eq] using hi
  · rw [hG5eq]; exact hDet5_0
  · intro v hKer i
    rw [hG5eq] at hKer
    have hadj : ∀ r c : Fin 5,
        sumFin (fun k : Fin 5 => adjGram5D1 r k * gram5D1 0 k c) = if r = c then 16 else 0 := by
      intro r c
      rw [List.all_eq_true] at hAdj5_0
      have hr := hAdj5_0 r (List.mem_finRange r)
      rw [List.all_eq_true] at hr
      have hrc := hr c (List.mem_finRange c)
      simp only [beq_iff_eq] at hrc
      by_cases heq : r = c
      · subst heq; simpa using hrc
      · simp [heq] at hrc ⊢; exact hrc
    exact trivial_kernel5_of_adj adjGram5D1 (gram5D1 0) v hadj hKer i

-- ============================================================================
-- 4. Abelian Echo-Time Shell, Chinese Remainder Period Isomorphism, and Heisenberg Contrast
-- ============================================================================

def echoBall3DNum (r : Nat) : Int :=
  let ri : Int := r
  4 * ri * ri * ri + 6 * ri * ri + 8 * ri + 3

def echoBall3D (r : Nat) : Int :=
  echoBall3DNum r / 3

def fwdDiff1 (f : Nat → Int) (r : Nat) : Int := f (r + 1) - f r
def fwdDiff2 (f : Nat → Int) (r : Nat) : Int := fwdDiff1 (fwdDiff1 f) r
def fwdDiff3 (f : Nat → Int) (r : Nat) : Int := fwdDiff1 (fwdDiff2 f) r
def fwdDiff4 (f : Nat → Int) (r : Nat) : Int := fwdDiff1 (fwdDiff3 f) r

theorem echoBall3DNum_div3 (r : Nat) :
    3 * echoBall3D r = echoBall3DNum r := by
  induction r with
  | zero => decide
  | succ r ih =>
    have hstep : echoBall3DNum (r + 1) = echoBall3DNum r + 3 * (4 * (r + 1 : Int) * (r + 1 : Int) + 2) := by
      dsimp [echoBall3DNum]; grind
    dsimp [echoBall3D] at ih ⊢
    omega

/-- Exact count of integer points `(y, z) ∈ ℤ²` on the 2D `ℓ_1`-diamond `|y| + |z| = k`,
    summed over `x ∈ [-r .. r]` to match the 3D `ℓ_1` echo shell `|x| + |y| + |z| = r`. -/
def l1Diamond2D (k : Nat) : Int :=
  if k = 0 then 1 else 4 * (k : Int)

def sumPosSlices : Nat → Int
  | 0 => 0
  | k + 1 => sumPosSlices k + 2 * l1Diamond2D k

theorem sumPosSlices_closed : ∀ (r : Nat),
    sumPosSlices (r + 1) = 2 + 4 * (r : Int) * (r + 1 : Int)
  | 0 => rfl
  | r + 1 => by
    have ih := sumPosSlices_closed r
    have h1 : l1Diamond2D (r + 1) = 4 * (r + 1 : Int) := rfl
    change sumPosSlices (r + 1) + 2 * l1Diamond2D (r + 1) = 2 + 4 * (r + 1 : Int) * (r + 1 + 1 : Int)
    rw [ih, h1]
    grind

def l1Sphere3DCount (r : Nat) : Int :=
  l1Diamond2D r + sumPosSlices r

theorem distinctList_append {α : Type} (xs ys : List α)
    (hdX : DistinctList xs) (hdY : DistinctList ys) (hDisj : ∀ x ∈ xs, ∀ y ∈ ys, x ≠ y) :
    DistinctList (xs ++ ys) := by
  induction xs with
  | nil => exact hdY
  | cons x xs ih =>
    rcases hdX with ⟨hxXs, hdXs⟩
    simp only [List.cons_append, DistinctList]
    refine ⟨?_, ih hdXs (fun u hu v hv => hDisj u (List.Mem.tail x hu) v hv)⟩
    intro z hz
    rw [List.mem_append] at hz
    rcases hz with hzL | hzR
    · exact hxXs z hzL
    · exact hDisj x (List.Mem.head xs) z hzR

def pairProd {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun x => ys.map fun y => (x, y)

theorem mem_pairProd {α β : Type} (xs : List α) (ys : List β) (p : α × β) :
    p ∈ pairProd xs ys ↔ p.1 ∈ xs ∧ p.2 ∈ ys := by
  rcases p with ⟨a, b⟩
  simp only [pairProd, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨x, hx, y, hy, heq⟩
    injection heq with h1 h2
    subst h1; subst h2
    exact ⟨hx, hy⟩
  · rintro ⟨ha, hb⟩
    exact ⟨a, ha, b, hb, rfl⟩

theorem distinctList_map_pair {α β : Type} (x : α) : ∀ (ys : List β),
    DistinctList ys → DistinctList (ys.map fun y => (x, y))
  | [], _ => trivial
  | y :: ys, ⟨hy, hd⟩ => by
    refine ⟨?_, distinctList_map_pair x ys hd⟩
    intro z hz heq
    rw [List.mem_map] at hz
    rcases hz with ⟨y', hy', rfl⟩
    injection heq with _ hyy
    exact hy y' hy' hyy

theorem distinctList_pairProd {α β : Type} : ∀ (xs : List α) (ys : List β),
    DistinctList xs → DistinctList ys → DistinctList (pairProd xs ys)
  | [], _, _, _ => trivial
  | x :: xs, ys, ⟨hx, hdX⟩, hdY => by
    simp only [pairProd, List.flatMap_cons]
    apply distinctList_append
    · exact distinctList_map_pair x ys hdY
    · exact distinctList_pairProd xs ys hdX hdY
    · intro u hu v hv heq
      rw [List.mem_map] at hu
      rcases hu with ⟨y1, _, rfl⟩
      have hvMem : v ∈ pairProd xs ys := hv
      rw [mem_pairProd] at hvMem
      have hxv : x = v.1 := congrArg Prod.fst heq
      exact hx v.1 hvMem.1 hxv

theorem length_pairProd {α β : Type} (xs : List α) (ys : List β) :
    (pairProd xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [pairProd]
  | cons x xs ih =>
    simp only [pairProd, List.flatMap_cons, List.length_append, List.length_map, List.length_cons] at ih ⊢
    rw [ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

def twoSigns (k : Nat) : List Int := [(k : Int), -(k : Int)]

theorem mem_twoSigns {k : Nat} (hk : 1 ≤ k) (x : Int) :
    x ∈ twoSigns k ↔ x.natAbs = k := by
  dsimp [twoSigns]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem distinctList_twoSigns {k : Nat} (hk : 1 ≤ k) :
    DistinctList (twoSigns k) := by
  dsimp [twoSigns, DistinctList]
  refine ⟨?_, (fun _ h => nomatch h), trivial⟩
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  subst hy; omega

def l1Interior2D (m : Nat) : Nat → List (Int × Int)
  | 0 => []
  | j + 1 => pairProd (twoSigns (j + 1)) (twoSigns (m - j)) ++ l1Interior2D m j

theorem mem_l1Interior2D (m : Nat) : ∀ (n : Nat),
    n ≤ m → ∀ (p : Int × Int),
    (p ∈ l1Interior2D m n ↔
      1 ≤ p.1.natAbs ∧ p.1.natAbs ≤ n ∧ p.1.natAbs + p.2.natAbs = m + 1)
  | 0, _, p => by simp [l1Interior2D]; omega
  | j + 1, hnm, p => by
    simp only [l1Interior2D, List.mem_append, mem_pairProd,
        mem_twoSigns (by omega : 1 ≤ j + 1), mem_twoSigns (by omega : 1 ≤ m - j),
        mem_l1Interior2D m j (by omega)]
    omega

theorem distinctList_l1Interior2D (m : Nat) : ∀ (n : Nat),
    n ≤ m → DistinctList (l1Interior2D m n)
  | 0, _ => trivial
  | j + 1, hnm => by
    simp only [l1Interior2D]
    apply distinctList_append
    · exact distinctList_pairProd _ _ (distinctList_twoSigns (by omega)) (distinctList_twoSigns (by omega))
    · exact distinctList_l1Interior2D m j (by omega)
    · intro u hu v hv heq
      rw [mem_pairProd, mem_twoSigns (by omega)] at hu
      rw [mem_l1Interior2D m j (by omega)] at hv
      subst heq; omega

theorem length_l1Interior2D (m : Nat) : ∀ (n : Nat),
    (l1Interior2D m n).length = 4 * n
  | 0 => rfl
  | j + 1 => by
    simp only [l1Interior2D, List.length_append, length_pairProd, length_l1Interior2D m j]
    dsimp [twoSigns]; omega

/-- Constructive duplicate-free list of all integer lattice points `(y, z) ∈ ℤ²` with `|y| + |z| = k`. -/
def l1Sphere2D : Nat → List (Int × Int)
  | 0 => [(0, 0)]
  | m + 1 =>
    pairProd [0] (twoSigns (m + 1)) ++
    (pairProd (twoSigns (m + 1)) [0] ++ l1Interior2D m m)

theorem mem_l1Sphere2D : ∀ (k : Nat) (p : Int × Int),
    p ∈ l1Sphere2D k ↔ p.1.natAbs + p.2.natAbs = k
  | 0, (y, z) => by
    simp only [l1Sphere2D, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    omega
  | m + 1, (y, z) => by
    simp only [l1Sphere2D, List.mem_append, mem_pairProd,
        mem_twoSigns (by omega : 1 ≤ m + 1),
        mem_l1Interior2D m m (Nat.le_refl m),
        List.mem_cons, List.not_mem_nil, or_false]
    omega

theorem distinctList_l1Sphere2D : ∀ (k : Nat), DistinctList (l1Sphere2D k)
  | 0 => ⟨(fun _ h => nomatch h), trivial⟩
  | m + 1 => by
    simp only [l1Sphere2D]
    have hd0 : DistinctList ([0] : List Int) := ⟨(fun _ h => nomatch h), trivial⟩
    apply distinctList_append
    · exact distinctList_pairProd _ _ hd0 (distinctList_twoSigns (by omega))
    · apply distinctList_append
      · exact distinctList_pairProd _ _ (distinctList_twoSigns (by omega)) hd0
      · exact distinctList_l1Interior2D m m (Nat.le_refl m)
      · intro u hu v hv heq
        rw [mem_pairProd, mem_twoSigns (by omega)] at hu
        rw [mem_l1Interior2D m m (Nat.le_refl m)] at hv
        subst heq; omega
    · intro u hu v hv heq
      rw [mem_pairProd] at hu
      have hu0 : u.1 = 0 := by simpa using hu.1
      rw [List.mem_append, mem_pairProd, mem_twoSigns (by omega),
          mem_l1Interior2D m m (Nat.le_refl m)] at hv
      subst heq
      rcases hv with hv1 | hv2 <;> omega

theorem length_l1Sphere2D_eq_diamond (k : Nat) :
    ((l1Sphere2D k).length : Int) = l1Diamond2D k := by
  cases k with
  | zero => rfl
  | succ m =>
    simp only [l1Sphere2D, l1Diamond2D, List.length_append, length_pairProd, length_l1Interior2D]
    dsimp [twoSigns]
    omega

def l1PosSlices3D (r : Nat) : Nat → List (Int × Int × Int)
  | 0 => []
  | k + 1 => pairProd (twoSigns (r - k)) (l1Sphere2D k) ++ l1PosSlices3D r k

theorem mem_l1PosSlices3D (r : Nat) : ∀ (n : Nat),
    n ≤ r → ∀ (p : Int × Int × Int),
    (p ∈ l1PosSlices3D r n ↔
      1 ≤ p.1.natAbs ∧ p.2.1.natAbs + p.2.2.natAbs < n ∧
      p.1.natAbs + p.2.1.natAbs + p.2.2.natAbs = r)
  | 0, _, p => by simp [l1PosSlices3D]
  | k + 1, hnr, p => by
    simp only [l1PosSlices3D, List.mem_append, mem_pairProd,
        mem_twoSigns (by omega : 1 ≤ r - k),
        mem_l1Sphere2D k, mem_l1PosSlices3D r k (by omega)]
    omega

theorem distinctList_l1PosSlices3D (r : Nat) : ∀ (n : Nat),
    n ≤ r → DistinctList (l1PosSlices3D r n)
  | 0, _ => trivial
  | k + 1, hnr => by
    simp only [l1PosSlices3D]
    apply distinctList_append
    · exact distinctList_pairProd _ _ (distinctList_twoSigns (by omega)) (distinctList_l1Sphere2D k)
    · exact distinctList_l1PosSlices3D r k (by omega)
    · intro u hu v hv heq
      rw [mem_pairProd, mem_l1Sphere2D k] at hu
      rw [mem_l1PosSlices3D r k (by omega)] at hv
      subst heq; omega

theorem length_l1PosSlices3D (r : Nat) : ∀ (n : Nat),
    ((l1PosSlices3D r n).length : Int) = sumPosSlices n
  | 0 => rfl
  | k + 1 => by
    simp only [l1PosSlices3D, sumPosSlices, List.length_append, length_pairProd]
    have h2 : (twoSigns (r - k)).length = 2 := rfl
    rw [h2]
    have ih := length_l1PosSlices3D r k
    have hd := length_l1Sphere2D_eq_diamond k
    omega

/-- Constructive duplicate-free list of all `(x, y, z) ∈ ℤ³` on the ideal `ℓ_1` echo shell
    `|x| + |y| + |z| = r`. -/
def l1Sphere3D (r : Nat) : List (Int × Int × Int) :=
  pairProd [0] (l1Sphere2D r) ++ l1PosSlices3D r r

theorem mem_l1Sphere3D (r : Nat) (p : Int × Int × Int) :
    p ∈ l1Sphere3D r ↔ p.1.natAbs + p.2.1.natAbs + p.2.2.natAbs = r := by
  simp only [l1Sphere3D, List.mem_append, mem_pairProd, mem_l1Sphere2D r,
      mem_l1PosSlices3D r r (Nat.le_refl r), List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem distinctList_l1Sphere3D (r : Nat) : DistinctList (l1Sphere3D r) := by
  simp only [l1Sphere3D]
  have hd0 : DistinctList ([0] : List Int) := ⟨(fun _ h => nomatch h), trivial⟩
  apply distinctList_append
  · exact distinctList_pairProd _ _ hd0 (distinctList_l1Sphere2D r)
  · exact distinctList_l1PosSlices3D r r (Nat.le_refl r)
  · intro u hu v hv heq
    rw [mem_pairProd] at hu
    have hu0 : u.1 = 0 := by simpa using hu.1
    rw [mem_l1PosSlices3D r r (Nat.le_refl r)] at hv
    subst heq; omega

theorem length_l1Sphere3D (r : Nat) :
    ((l1Sphere3D r).length : Int) = l1Sphere3DCount r := by
  simp only [l1Sphere3D, l1Sphere3DCount, List.length_append, length_pairProd]
  have h1 : ([0] : List Int).length = 1 := rfl
  rw [h1, Nat.one_mul]
  have hd := length_l1Sphere2D_eq_diamond r
  have hp := length_l1PosSlices3D r r
  omega

/-- Constructive duplicate-free list of all `(x, y, z) ∈ ℤ³` inside the ideal `ℓ_1` echo ball
    `|x| + |y| + |z| ≤ r`. -/
def l1Ball3D : Nat → List (Int × Int × Int)
  | 0 => l1Sphere3D 0
  | r + 1 => l1Sphere3D (r + 1) ++ l1Ball3D r

theorem mem_l1Ball3D : ∀ (r : Nat) (p : Int × Int × Int),
    p ∈ l1Ball3D r ↔ p.1.natAbs + p.2.1.natAbs + p.2.2.natAbs ≤ r
  | 0, p => by simp only [l1Ball3D, mem_l1Sphere3D]; omega
  | r + 1, p => by
    simp only [l1Ball3D, List.mem_append, mem_l1Sphere3D (r + 1), mem_l1Ball3D r]
    omega

theorem distinctList_l1Ball3D : ∀ (r : Nat), DistinctList (l1Ball3D r)
  | 0 => distinctList_l1Sphere3D 0
  | r + 1 => by
    simp only [l1Ball3D]
    apply distinctList_append
    · exact distinctList_l1Sphere3D (r + 1)
    · exact distinctList_l1Ball3D r
    · intro u hu v hv heq
      rw [mem_l1Sphere3D (r + 1)] at hu
      rw [mem_l1Ball3D r] at hv
      subst heq; omega

/-- Universal echo-ball cardinality, spherical shell, and finite-difference theorem (`∀ r : Nat`):
    1. `l1Ball3D r` and `l1Sphere3D r` enumerate **without duplicates** all integer lattice points
       `{(x, y, z) ∈ ℤ³ : |x| + |y| + |z| ≤ r}` and `{(x, y, z) ∈ ℤ³ : |x| + |y| + |z| = r}`;
    2. Their exact cardinalities satisfy `|l1Ball3D r| = echoBall3D r` (`3 * M(r) = 4 r^3 + 6 r^2 + 8 r + 3`,
       `M(0) = 1`) and `|l1Sphere3D (r + 1)| = M(r + 1) - M(r) = 4 (r + 1)^2 + 2` (`S(r) = 4 r^2 + 2` for `r ≥ 1`);
    3. `Δ³ M(r) = 8` and `Δ⁴ M(r) = 0` for all `r : Nat`. -/
theorem echo_ball_shell_and_finite_differences (r : Nat) :
    DistinctList (l1Ball3D r) ∧
    DistinctList (l1Sphere3D (r + 1)) ∧
    (∀ p : Int × Int × Int, p ∈ l1Ball3D r ↔ p.1.natAbs + p.2.1.natAbs + p.2.2.natAbs ≤ r) ∧
    (∀ p : Int × Int × Int, p ∈ l1Sphere3D (r + 1) ↔ p.1.natAbs + p.2.1.natAbs + p.2.2.natAbs = r + 1) ∧
    ((l1Ball3D r).length : Int) = echoBall3D r ∧
    ((l1Sphere3D (r + 1)).length : Int) = 4 * (r + 1 : Int) * (r + 1 : Int) + 2 ∧
    3 * echoBall3D r = 4 * (r : Int) * (r : Int) * (r : Int) + 6 * (r : Int) * (r : Int) + 8 * (r : Int) + 3 ∧
    echoBall3D 0 = 1 ∧
    echoBall3D (r + 1) - echoBall3D r = 4 * (r + 1 : Int) * (r + 1 : Int) + 2 ∧
    fwdDiff3 echoBall3D r = 8 ∧
    fwdDiff4 echoBall3D r = 0 := by
  have hPoly : ∀ k : Nat,
      echoBall3D (k + 1) - echoBall3D k = 4 * (k + 1 : Int) * (k + 1 : Int) + 2 ∧
      l1Sphere3DCount (k + 1) = 4 * (k + 1 : Int) * (k + 1 : Int) + 2 := by
    intro k
    have hk0 := echoBall3DNum_div3 k
    have hk1 := echoBall3DNum_div3 (k + 1)
    dsimp [echoBall3DNum] at hk0 hk1
    have hSh3 : 3 * (echoBall3D (k + 1) - echoBall3D k) =
        3 * (4 * (k + 1 : Int) * (k + 1 : Int) + 2) := by grind
    have hl1k : l1Sphere3DCount (k + 1) = 4 * (k + 1 : Int) * (k + 1 : Int) + 2 := by
      dsimp [l1Sphere3DCount]
      have hd : l1Diamond2D (k + 1) = 4 * (k + 1 : Int) := rfl
      rw [hd, sumPosSlices_closed k]
      grind
    exact ⟨by omega, hl1k⟩
  have hBallCard : ∀ k : Nat, ((l1Ball3D k).length : Int) = echoBall3D k := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      dsimp [l1Ball3D]
      rw [List.length_append]
      have hs := length_l1Sphere3D (k + 1)
      rcases hPoly k with ⟨hStep, hCnt⟩
      omega
  have h0 := echoBall3DNum_div3 r
  have h1 := echoBall3DNum_div3 (r + 1)
  have h2 := echoBall3DNum_div3 (r + 2)
  have h3 := echoBall3DNum_div3 (r + 3)
  have h4 := echoBall3DNum_div3 (r + 4)
  dsimp [echoBall3DNum] at h0 h1 h2 h3 h4
  have hd3_3 : 3 * fwdDiff3 echoBall3D r = 24 := by
    dsimp [fwdDiff3, fwdDiff2, fwdDiff1]; grind
  have hd4_3 : 3 * fwdDiff4 echoBall3D r = 0 := by
    dsimp [fwdDiff4, fwdDiff3, fwdDiff2, fwdDiff1]; grind
  have hSphCard : ((l1Sphere3D (r + 1)).length : Int) = 4 * (r + 1 : Int) * (r + 1 : Int) + 2 := by
    rw [length_l1Sphere3D (r + 1), (hPoly r).2]
  exact ⟨distinctList_l1Ball3D r, distinctList_l1Sphere3D (r + 1),
         mem_l1Ball3D r, mem_l1Sphere3D (r + 1),
         hBallCard r, hSphCard, h0, by decide, (hPoly r).1, by omega, by omega⟩

/- Chinese Remainder Decomposition `ℤ_{p1*p2*p3} ≅ ℤ_{p1} × ℤ_{p2} × ℤ_{p3}` of One Composite Period. -/

def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ ::
      (finList n).map (fun i => ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem finList_length : ∀ (n : Nat), (finList n).length = n
  | 0 => rfl
  | n + 1 => by simp [finList, finList_length n]

theorem mem_finList : ∀ {n : Nat} (i : Fin n), i ∈ finList n
  | 0, i => Fin.elim0 i
  | n + 1, ⟨0, _⟩ => List.Mem.head _
  | n + 1, ⟨k + 1, hk⟩ => by
    simp only [finList, List.mem_cons, List.mem_map]
    refine Or.inr ⟨⟨k, Nat.lt_of_succ_lt_succ hk⟩, mem_finList _, rfl⟩

theorem distinctList_finList : ∀ (n : Nat), DistinctList (finList n)
  | 0 => trivial
  | n + 1 => by
    refine ⟨?_, ?_⟩
    · intro y hy heq
      simp only [List.mem_map] at hy
      rcases hy with ⟨j, _, rfl⟩
      have hv := congrArg Fin.val heq
      dsimp at hv; omega
    · have ih := distinctList_finList n
      generalize finList n = xs at ih
      induction xs with
      | nil => trivial
      | cons a as ihas =>
        rcases ih with ⟨ha, hd⟩
        refine ⟨?_, ihas hd⟩
        intro y hy heq
        simp only [List.mem_map] at hy
        rcases hy with ⟨b, hb, rfl⟩
        have hab : a = b := Fin.ext (by have hv := congrArg Fin.val heq; dsimp at hv; omega)
        exact ha b hb hab

def allFinProd3 (p1 p2 p3 : Nat) : List (Fin p1 × Fin p2 × Fin p3) :=
  (finList p1).flatMap fun a =>
    (finList p2).flatMap fun b =>
      (finList p3).map fun c => (a, b, c)

theorem mem_allFinProd3 (p1 p2 p3 : Nat) (x : Fin p1 × Fin p2 × Fin p3) :
    x ∈ allFinProd3 p1 p2 p3 := by
  rcases x with ⟨a, b, c⟩
  simp only [allFinProd3, List.mem_flatMap, List.mem_map]
  exact ⟨a, mem_finList a, b, mem_finList b, c, mem_finList c, rfl⟩

theorem length_flatMap_const {α β : Type} (xs : List α) (f : α → List β) (k : Nat)
    (hf : ∀ x, (f x).length = k) :
    (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    simp only [List.flatMap_cons, List.length_append, hf x, ih, List.length_cons]
    grind

theorem allFinProd3_length (p1 p2 p3 : Nat) :
    (allFinProd3 p1 p2 p3).length = p1 * p2 * p3 := by
  dsimp [allFinProd3]
  have h3 : ∀ (a : Fin p1) (b : Fin p2),
      ((finList p3).map fun c => (a, b, c)).length = p3 := by
    intro _ _; simp [finList_length]
  have h2 : ∀ (a : Fin p1),
      ((finList p2).flatMap fun b => (finList p3).map fun c => (a, b, c)).length = p2 * p3 := by
    intro a
    rw [length_flatMap_const _ _ p3 (h3 a), finList_length]
  rw [length_flatMap_const _ _ (p2 * p3) h2, finList_length]
  grind

def crtMod3 (p1 p2 p3 : Nat) (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3)
    (t : Fin (p1 * p2 * p3)) : Fin p1 × Fin p2 × Fin p3 :=
  (⟨t.val % p1, Nat.mod_lt _ hp1⟩,
   ⟨t.val % p2, Nat.mod_lt _ hp2⟩,
   ⟨t.val % p3, Nat.mod_lt _ hp3⟩)

theorem coprime_mul_dvd {a b d : Nat} (hab : Nat.Coprime a b) (ha : a ∣ d) (hb : b ∣ d) :
    a * b ∣ d := by
  rcases ha with ⟨k, rfl⟩
  rcases hab.symm.dvd_of_dvd_mul_left hb with ⟨m, rfl⟩
  exact ⟨m, by grind⟩

theorem dvd_sub_of_mod_eq {x y p : Nat} (hle : x ≤ y) (hmod : x % p = y % p) :
    p ∣ (y - x) := by
  refine ⟨y / p - x / p, ?_⟩
  have hx := Nat.div_add_mod x p
  have hy := Nat.div_add_mod y p
  have hqle : x / p ≤ y / p := by
    by_cases hlt : y / p < x / p
    · exfalso
      have h1 : y / p + 1 ≤ x / p := by omega
      have h2 : p * (y / p + 1) ≤ p * (x / p) := Nat.mul_le_mul_left p h1
      have h3 : p * (y / p + 1) = p * (y / p) + p := by grind
      have hrem : y % p < p := by
        by_cases hp0 : p = 0
        · subst hp0; simp at hx hy; omega
        · exact Nat.mod_lt y (by omega)
      omega
    · omega
  have hmul : p * (y / p - x / p) = p * (y / p) - p * (x / p) := Nat.mul_sub_left_distrib p (y / p) (x / p)
  omega

theorem crtMod3_injective (p1 p2 p3 : Nat) (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3)
    (h12 : Nat.Coprime p1 p2) (h13 : Nat.Coprime p1 p3) (h23 : Nat.Coprime p2 p3)
    (t1 t2 : Fin (p1 * p2 * p3))
    (heq : crtMod3 p1 p2 p3 hp1 hp2 hp3 t1 = crtMod3 p1 p2 p3 hp1 hp2 hp3 t2) :
    t1 = t2 := by
  have hm1 : t1.val % p1 = t2.val % p1 := congrArg (fun r => r.1.val) heq
  have hm2 : t1.val % p2 = t2.val % p2 := congrArg (fun r => r.2.1.val) heq
  have hm3 : t1.val % p3 = t2.val % p3 := congrArg (fun r => r.2.2.val) heq
  have h12_3 : Nat.Coprime (p1 * p2) p3 := h13.mul_left h23
  have hdvd_zero : ∀ {d : Nat}, d < p1 * p2 * p3 → p1 ∣ d → p2 ∣ d → p3 ∣ d → d = 0 := by
    intro d hlt d1 d2 d3
    have d12 : p1 * p2 ∣ d := coprime_mul_dvd h12 d1 d2
    have d123 : (p1 * p2) * p3 ∣ d := coprime_mul_dvd h12_3 d12 d3
    rcases d123 with ⟨q, rfl⟩
    cases q with
    | zero => simp
    | succ q' =>
      have hpos : p1 * p2 * p3 * 1 ≤ p1 * p2 * p3 * (q' + 1) :=
        Nat.mul_le_mul_left (p1 * p2 * p3) (by omega)
      omega
  by_cases hle : t1.val ≤ t2.val
  · have hz : t2.val - t1.val = 0 :=
      hdvd_zero (by omega) (dvd_sub_of_mod_eq hle hm1) (dvd_sub_of_mod_eq hle hm2) (dvd_sub_of_mod_eq hle hm3)
    exact Fin.ext (by omega)
  · have hle2 : t2.val ≤ t1.val := by omega
    have hz : t1.val - t2.val = 0 :=
      hdvd_zero (by omega) (dvd_sub_of_mod_eq hle2 hm1.symm) (dvd_sub_of_mod_eq hle2 hm2.symm) (dvd_sub_of_mod_eq hle2 hm3.symm)
    exact Fin.ext (by omega)

def findPreimage {α β : Type} [DecidableEq β] (f : α → β) (target : β) : List α → Option α
  | [] => none
  | x :: xs => if f x = target then some x else findPreimage f target xs

theorem findPreimage_spec {α β : Type} [DecidableEq β] (f : α → β) (target : β) :
    ∀ (xs : List α),
      (∀ x ∈ xs, f x ≠ target) ∨ (∃ x, findPreimage f target xs = some x ∧ f x = target)
  | [] => Or.inl (fun _ h => by simp at h)
  | x :: xs => by
    dsimp [findPreimage]
    by_cases hx : f x = target
    · exact Or.inr ⟨x, by simp [hx], hx⟩
    · simp only [hx, ↓reduceIte]
      rcases findPreimage_spec f target xs with hNone | ⟨w, hw, hfw⟩
      · refine Or.inl ?_
        intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hmem
        · exact hx
        · exact hNone y hmem
      · exact Or.inr ⟨w, hw, hfw⟩

/-- Computable reconstruction of the single period phase `t ∈ Fin (p1 * p2 * p3)` from `(r1, r2, r3)`. -/
def crtInv (p1 p2 p3 : Nat) (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3)
    (r : Fin p1 × Fin p2 × Fin p3) : Fin (p1 * p2 * p3) :=
  have hpos : 0 < p1 * p2 * p3 := Nat.mul_pos (Nat.mul_pos hp1 hp2) hp3
  match findPreimage (crtMod3 p1 p2 p3 hp1 hp2 hp3) r (finList (p1 * p2 * p3)) with
  | some t => t
  | none => ⟨0, hpos⟩

/-- Constructive Chinese Remainder Isomorphism `ℤ_{p1*p2*p3} ≅ ℤ_{p1} × ℤ_{p2} × ℤ_{p3}`:
    for **any** positive pairwise coprime periods `p1, p2, p3`, a single cyclic clock of length
    `p1 * p2 * p3` bijects via `crtMod3` / `crtInv` with three independent commuting clocks
    `(Fin p1, Fin p2, Fin p3)`, preserving both modular addition and modular multiplication. -/
theorem crt_composite_period_ring_isomorphism (p1 p2 p3 : Nat)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3)
    (h12 : Nat.Coprime p1 p2) (h13 : Nat.Coprime p1 p3) (h23 : Nat.Coprime p2 p3) :
    let hpos : 0 < p1 * p2 * p3 := Nat.mul_pos (Nat.mul_pos hp1 hp2) hp3
    let φ := crtMod3 p1 p2 p3 hp1 hp2 hp3
    let ψ := crtInv p1 p2 p3 hp1 hp2 hp3
    (∀ r : Fin p1 × Fin p2 × Fin p3, φ (ψ r) = r) ∧
    (∀ t : Fin (p1 * p2 * p3), ψ (φ t) = t) ∧
    (∀ t s : Fin (p1 * p2 * p3),
      φ ⟨(t.val + s.val) % (p1 * p2 * p3), Nat.mod_lt _ hpos⟩ =
        (⟨(t.val % p1 + s.val % p1) % p1, Nat.mod_lt _ hp1⟩,
         ⟨(t.val % p2 + s.val % p2) % p2, Nat.mod_lt _ hp2⟩,
         ⟨(t.val % p3 + s.val % p3) % p3, Nat.mod_lt _ hp3⟩)) ∧
    (∀ t s : Fin (p1 * p2 * p3),
      φ ⟨(t.val * s.val) % (p1 * p2 * p3), Nat.mod_lt _ hpos⟩ =
        (⟨(t.val % p1 * (s.val % p1)) % p1, Nat.mod_lt _ hp1⟩,
         ⟨(t.val % p2 * (s.val % p2)) % p2, Nat.mod_lt _ hp2⟩,
         ⟨(t.val % p3 * (s.val % p3)) % p3, Nat.mod_lt _ hp3⟩)) := by
  let φ := crtMod3 p1 p2 p3 hp1 hp2 hp3
  let ψ := crtInv p1 p2 p3 hp1 hp2 hp3
  have hSurj : ∀ r : Fin p1 × Fin p2 × Fin p3, ∃ t, findPreimage φ r (finList (p1 * p2 * p3)) = some t ∧ φ t = r := by
    intro r
    rcases findPreimage_spec φ r (finList (p1 * p2 * p3)) with hMiss | hHit
    · exfalso
      have hMemErase : ∀ x ∈ finList (p1 * p2 * p3), φ x ∈ eraseFirst r (allFinProd3 p1 p2 p3) := by
        intro x hx
        exact mem_eraseFirst_of_ne r (φ x) (allFinProd3 p1 p2 p3)
          (mem_allFinProd3 p1 p2 p3 (φ x)) (hMiss x hx)
      have hInjOn : ∀ x ∈ finList (p1 * p2 * p3), ∀ y ∈ finList (p1 * p2 * p3), φ x = φ y → x = y :=
        fun x _ y _ heq => crtMod3_injective p1 p2 p3 hp1 hp2 hp3 h12 h13 h23 x y heq
      have hLe := length_le_of_distinct_inj_into φ (finList (p1 * p2 * p3))
        (eraseFirst r (allFinProd3 p1 p2 p3)) (distinctList_finList _) hMemErase hInjOn
      have hEqU := length_eq_succ_eraseFirst r (allFinProd3 p1 p2 p3) (mem_allFinProd3 p1 p2 p3 r)
      rw [finList_length] at hLe
      rw [allFinProd3_length] at hEqU
      omega
    · exact hHit
  have hRightInv : ∀ r : Fin p1 × Fin p2 × Fin p3, φ (ψ r) = r := by
    intro r
    rcases hSurj r with ⟨t, hfind, hφt⟩
    dsimp [ψ, crtInv]
    rw [hfind]
    exact hφt
  refine ⟨hRightInv, ?_, ?_, ?_⟩
  · intro t
    exact crtMod3_injective p1 p2 p3 hp1 hp2 hp3 h12 h13 h23 (ψ (φ t)) t (hRightInv (φ t))
  · intro t s
    have d1 : p1 ∣ p1 * p2 * p3 := ⟨p2 * p3, by grind⟩
    have d2 : p2 ∣ p1 * p2 * p3 := ⟨p1 * p3, by grind⟩
    have d3 : p3 ∣ p1 * p2 * p3 := ⟨p1 * p2, by grind⟩
    apply Prod.ext
    · apply Fin.ext; dsimp [φ, crtMod3]; rw [Nat.mod_mod_of_dvd _ d1, Nat.add_mod]
    · apply Prod.ext
      · apply Fin.ext; dsimp [φ, crtMod3]; rw [Nat.mod_mod_of_dvd _ d2, Nat.add_mod]
      · apply Fin.ext; dsimp [φ, crtMod3]; rw [Nat.mod_mod_of_dvd _ d3, Nat.add_mod]
  · intro t s
    have d1 : p1 ∣ p1 * p2 * p3 := ⟨p2 * p3, by grind⟩
    have d2 : p2 ∣ p1 * p2 * p3 := ⟨p1 * p3, by grind⟩
    have d3 : p3 ∣ p1 * p2 * p3 := ⟨p1 * p2, by grind⟩
    apply Prod.ext
    · apply Fin.ext; dsimp [φ, crtMod3]; rw [Nat.mod_mod_of_dvd _ d1, Nat.mul_mod]
    · apply Prod.ext
      · apply Fin.ext; dsimp [φ, crtMod3]; rw [Nat.mod_mod_of_dvd _ d2, Nat.mul_mod]
      · apply Fin.ext; dsimp [φ, crtMod3]; rw [Nat.mod_mod_of_dvd _ d3, Nat.mul_mod]

/- Contrast with the Integer Heisenberg Group `H_3(ℤ)` and Non-Backtracking Two-Step Coincidences. -/

abbrev HeisenbergZ := Int × Int × Int

theorem heis_ext {p q : HeisenbergZ}
    (h1 : p.1 = q.1) (h2 : p.2.1 = q.2.1) (h3 : p.2.2 = q.2.2) : p = q := by
  rcases p with ⟨x1, y1, z1⟩
  rcases q with ⟨x2, y2, z2⟩
  dsimp at h1 h2 h3
  rw [h1, h2, h3]

def heisMul (p q : HeisenbergZ) : HeisenbergZ :=
  (p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2 + p.1 * q.2.1)

def heisOne : HeisenbergZ := (0, 0, 0)

def heisInv (p : HeisenbergZ) : HeisenbergZ :=
  (-p.1, -p.2.1, -p.2.2 + p.1 * p.2.1)

def heisA : HeisenbergZ := (1, 0, 0)
def heisB : HeisenbergZ := (0, 1, 0)
def heisC : HeisenbergZ := (0, 0, 1)

def heisPow (g : HeisenbergZ) : Nat → HeisenbergZ
  | 0 => heisOne
  | n + 1 => heisMul (heisPow g n) g

theorem heisPow_A_B_C : ∀ (n : Nat),
    heisPow heisA n = ((n : Int), 0, 0) ∧
    heisPow heisB n = (0, (n : Int), 0) ∧
    heisPow heisC n = (0, 0, (n : Int))
  | 0 => ⟨rfl, rfl, rfl⟩
  | n + 1 => by
    rcases heisPow_A_B_C n with ⟨ha, hb, hc⟩
    refine ⟨?_, ?_, ?_⟩
    · dsimp [heisPow]; rw [ha]; dsimp [heisMul, heisA]
      exact heis_ext rfl rfl (by dsimp; omega)
    · dsimp [heisPow]; rw [hb]; rfl
    · dsimp [heisPow]; rw [hc]; dsimp [heisMul, heisC]
      exact heis_ext rfl rfl (by dsimp; omega)

/-- Group laws of `H_3(ℤ)` and exact `4n`-step macroscopic commutator drift:
    `(x1,y1,z1)·(x2,y2,z2) = (x1+x2, y1+y2, z1+z2 + x1*y2)` is an associative group with
    `A·B = C·B·A`, and for **every** `n : Nat`, `A^n · B^n · A^(-n) · B^(-n) = C^(n^2) = (0, 0, n^2)`. -/
theorem heisenberg_group_and_quadratic_commutator (p q r : HeisenbergZ) (n : Nat) :
    heisMul (heisMul p q) r = heisMul p (heisMul q r) ∧
    heisMul heisOne p = p ∧
    heisMul p heisOne = p ∧
    heisMul (heisInv p) p = heisOne ∧
    heisMul p (heisInv p) = heisOne ∧
    heisMul heisA heisB = heisMul heisC (heisMul heisB heisA) ∧
    heisMul
      (heisMul (heisPow heisA n) (heisPow heisB n))
      (heisMul (heisInv (heisPow heisA n)) (heisInv (heisPow heisB n))) =
        heisPow heisC (n * n) ∧
    heisPow heisC (n * n) = (0, 0, (n : Int) * (n : Int)) := by
  rcases p with ⟨x1, y1, z1⟩
  rcases q with ⟨x2, y2, z2⟩
  rcases r with ⟨x3, y3, z3⟩
  rcases heisPow_A_B_C n with ⟨ha, hb, _⟩
  rcases heisPow_A_B_C (n * n) with ⟨_, _, hcnn⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, by decide, ?_, ?_⟩
  · dsimp [heisMul]; apply heis_ext <;> (dsimp; grind)
  · dsimp [heisMul, heisOne]; apply heis_ext <;> (dsimp; omega)
  · dsimp [heisMul, heisOne]; apply heis_ext <;> (dsimp; omega)
  · dsimp [heisMul, heisInv, heisOne]; apply heis_ext <;> (dsimp; grind)
  · dsimp [heisMul, heisInv, heisOne]; apply heis_ext <;> (dsimp; grind)
  · rw [ha, hb, hcnn]
    dsimp [heisMul, heisInv]
    apply heis_ext <;> (dsimp; grind)
  · rw [hcnn]
    have hcast : ((n * n : Nat) : Int) = (n : Int) * (n : Int) := Int.natCast_mul n n
    rw [hcast]

def countMultiplicityAtLeast2 {α : Type} [DecidableEq α] (origin : α) (targets : List α) : Nat :=
  let dedup := targets.foldl (fun acc x => if x ∈ acc then acc else x :: acc) []
  (dedup.filter fun x =>
    (x != origin) &&
    decide (2 ≤ (targets.filter fun y => y == x).length)).length

def z3SixSteps : List HeisenbergZ :=
  [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]

def z3Add (p q : HeisenbergZ) : HeisenbergZ :=
  (p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2)

def z3Neg (p : HeisenbergZ) : HeisenbergZ :=
  (-p.1, -p.2.1, -p.2.2)

def z3TwoStepNonBacktrack : List HeisenbergZ :=
  z3SixSteps.flatMap fun g1 =>
    (z3SixSteps.filter fun g2 => g2 != z3Neg g1).map fun g2 => z3Add g1 g2

def heisTwoStepNonBacktrack : List HeisenbergZ :=
  z3SixSteps.flatMap fun g1 =>
    (z3SixSteps.filter fun g2 => g2 != heisInv g1).map fun g2 => heisMul g1 g2

-- Free-tree `F_3` reduced 2-step words over 6 signed generators `Fin 6` (opposite of `i` is `i xor 1`):
def f3SixGens : List (Fin 6) := List.finRange 6

def f3InvGen (g : Fin 6) : Fin 6 :=
  match g with
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩ => ⟨3, by decide⟩
  | ⟨3, _⟩ => ⟨2, by decide⟩
  | ⟨4, _⟩ => ⟨5, by decide⟩
  | ⟨5, _⟩ => ⟨4, by decide⟩

def f3TwoStepNonBacktrack : List (List (Fin 6)) :=
  f3SixGens.flatMap fun g1 =>
    (f3SixGens.filter fun g2 => g2 != f3InvGen g1).map fun g2 => [g1, g2]

/-- Exact two-step non-backtracking coincidence counts outside the source (`≥ 2` simultaneous
    arrivals among all `6 × 5 = 30` non-backtracking two-step walks):
    - Commuting `ℤ³`: **`12`** corners (`4` in each of the `3` coordinate planes);
    - Heisenberg `H_3(ℤ)`: **`8`** corners (`(A, C)` and `(B, C)` commute, while `(A, B)` splits);
    - Free tree `F_3`: **`0`** vertices (`30` distinct leaves of multiplicity `1`). -/
theorem two_step_coincidence_counts_z3_heisenberg_tree :
    (z3TwoStepNonBacktrack.length == 30) &&
    (heisTwoStepNonBacktrack.length == 30) &&
    (f3TwoStepNonBacktrack.length == 30) &&
    (countMultiplicityAtLeast2 (0, 0, 0) z3TwoStepNonBacktrack == 12) &&
    (countMultiplicityAtLeast2 (0, 0, 0) heisTwoStepNonBacktrack == 8) &&
    (countMultiplicityAtLeast2 [] f3TwoStepNonBacktrack == 0) = true := by
  decide

end Distinguishability
