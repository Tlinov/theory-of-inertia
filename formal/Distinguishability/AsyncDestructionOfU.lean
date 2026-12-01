import Distinguishability.PhaseDimensionSelection

namespace Distinguishability

/-!
# AsyncDestructionOfU: Dynamical Separation Between 3D Hurwitz Cells and 4D Split Controls

Formalizes three exact structural and dynamical distinctions (zero unproved holes, standard Lean 4
kernel foundations, zero float) separating the axis-cycling 3D Hurwitz rotor
`W_3 = (1 + A + B + AB) / 2` from the 4D rational negative control `U = (1 + AB)(1 + CD) / 2`:

1. **Universal Dyadic Single-Plane Quarter-Turn Impossibility (`∀ s ∈ ℕ`, `2D` without external partner):**
   For **every** dyadic scale `s ∈ ℕ` (`2^s` denominator), any unit-norm dyadic element
   `(x0 * 1 + x3 * AB) / 2^s` (`x0^2 + x3^2 = 4^s`) satisfies `x0 * x3 = 0` (`dyadic_sum_two_squares_eq_pow4`),
   so conjugation `(x0 + x3 AB) A (x0 - x3 AB)` has zero `B`-component and can **never** rotate
   `A ↦ ±B`. Equivalently, **every** `{1, AB}` dyadic factor with non-zero axis-mixing (`x0 * x3 ≠ 0`)
   has non-unit norm (`x0^2 + x3^2 ≠ 4^s`), so repeated steps of any **fixed** single-plane dyadic
   factor either strictly shrink (`< 1`, as for `(1 + AB) / 2`) or strictly blow up (`> 1`, as for
   `1 + AB`) unless paired in `1:1` lockstep with a compensating factor (or varied across ticks,
   e.g. `((1 + AB) / 2) * (1 + AB) = AB`).
   By contrast, in a single 3D cell `{1, A, B, AB}`, Euler's four-square sum
   `1^2 + 1^2 + 1^2 + 1^2 = 4 = 4^1` already achieves unit dyadic norm at `s = 1` with a **single
   fixed** step operator `W_3` cycling `A ↦ B ↦ AB ↦ A` (while fixing the diagonal axis `A + B + AB`).

2. **Self-Contained Unit Norm of `W_3^t` vs Symmetric Dyadic Factor Decay `‖U^t L_AB^d‖^2 = 2^{-d}`:**
   - Every power `W_3^t` (`∀ t ∈ ℕ`) stays strictly inside `{1, A, B, AB}` (`0` weight on masks
     `m ≥ 4`) and maintains exact unit dyadic norm `cl4FnNormSq (num(W_3^t)) = 4^t`.
   - Under the symmetric dyadic half-factor `L_AB = (1 + AB) / 2`, `t` synchronous steps followed
     by `d ≥ 1` uncompensated `{A, B}` steps (`U^t * L_AB^d`) satisfy
     `2^d * cl4FnNormSq (num) = 4^(t + d)` (`‖U^t L_AB^d‖^2 = 1 / 2^d < 1`), decaying strictly as
     `2^{-d}` with the accumulated step imbalance `d` (even though projective conjugation
     `L_AB X L_AB⁻¹` still rotates `{A, B}`).

3. **1-Vector Trajectory Rank Collapse (`rank_traj ≤ 2 < 4` on `span{A, B, C, D}` for all `t ∈ ℕ`):**
   - `cl4ToFn_mul_basis_hom` verifies that `cl4FnMul` agrees with `cl4Mul` on all `16 × 16` basis
     pairs of `Cl_{0,4}`.
   - Along the synchronous orbit `V(t) = U^t V(0) U^{-t}` (`conjIterTwoU`) for **any** initial
     1-vector `V(0) = a A + b B + c C + d D` in `span{A, B, C, D}`, **any three** linear observables
     on `span{A, B, C, D}` satisfy a non-trivial integer linear dependence across **all** `t ∈ ℕ`
     (`conjIterTwoU_three_linear_obs_dependent_all_t`), bounding the 1-vector trajectory rank by
     `≤ 2` (note: mixed vector+bivector initial states outside `span{A, B, C, D}` can reach higher
     rank, whereas for `W_3` starting at the single generator `A` the raw coordinates `(A, B, AB)`
     over `t = 0, 1, 2` have full rank `3`, or `2` after subtracting the fixed axis `A + B + AB`).
-/

-- ============================================================================
-- 1. Integer & Universal Dyadic Single-Plane Quarter-Turn Impossibility
-- ============================================================================

theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  by_cases hz : 0 ≤ z
  · exact Int.mul_nonneg hz hz
  · have hneg : 0 ≤ -z := by omega
    have hm : 0 ≤ (-z) * (-z) := Int.mul_nonneg hneg hneg
    have hsq : (-z) * (-z) = z * z := by grind
    omega

theorem int_sq_ge_four_of_abs_ge_two (z : Int) (h : z ≤ -2 ∨ 2 ≤ z) : 4 ≤ z * z := by
  rcases h with hle | hge
  · have hm : 2 ≤ -z := by omega
    have h4 : 2 * 2 ≤ (-z) * (-z) := Int.mul_le_mul hm hm (by omega) (by omega)
    have hsq : (-z) * (-z) = z * z := by grind
    omega
  · exact Int.mul_le_mul hge hge (by omega) (by omega)

theorem int_sum_two_squares_eq_one (x0 x3 : Int) (hUnit : x0 * x0 + x3 * x3 = 1) :
    (x0 = 1 ∧ x3 = 0) ∨ (x0 = -1 ∧ x3 = 0) ∨ (x0 = 0 ∧ x3 = 1) ∨ (x0 = 0 ∧ x3 = -1) := by
  have hx0_nn := int_sq_nonneg x0
  have hx3_nn := int_sq_nonneg x3
  have hx0_bound : -1 ≤ x0 ∧ x0 ≤ 1 := by
    refine ⟨?_, ?_⟩
    · by_cases h : -1 ≤ x0
      · exact h
      · have h4 := int_sq_ge_four_of_abs_ge_two x0 (Or.inl (by omega))
        omega
    · by_cases h : x0 ≤ 1
      · exact h
      · have h4 := int_sq_ge_four_of_abs_ge_two x0 (Or.inr (by omega))
        omega
  have hx3_bound : -1 ≤ x3 ∧ x3 ≤ 1 := by
    refine ⟨?_, ?_⟩
    · by_cases h : -1 ≤ x3
      · exact h
      · have h4 := int_sq_ge_four_of_abs_ge_two x3 (Or.inl (by omega))
        omega
    · by_cases h : x3 ≤ 1
      · exact h
      · have h4 := int_sq_ge_four_of_abs_ge_two x3 (Or.inr (by omega))
        omega
  have c0 : x0 = -1 ∨ x0 = 0 ∨ x0 = 1 := by omega
  have c3 : x3 = -1 ∨ x3 = 0 ∨ x3 = 1 := by omega
  rcases c0 with rfl | rfl | rfl <;> rcases c3 with rfl | rfl | rfl <;> omega

theorem integer_plane_rotor_cannot_turn_a_to_b (x0 x3 : Int)
    (hUnit : x0 * x0 + x3 * x3 = 1) :
    x0 * x3 = 0 ∧
    (let R := cl4Add (cl4Scale x0 cl4One) (cl4Scale x3 genAB)
     let Rbar := cl4Sub (cl4Scale x0 cl4One) (cl4Scale x3 genAB)
     let conjA := cl4Mul (cl4Mul R genA) Rbar
     conjA ≠ genB ∧ conjA ≠ cl4Scale (-1) genB) := by
  have hCases := int_sum_two_squares_eq_one x0 x3 hUnit
  rcases hCases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem int_sq_mod4 (z : Int) :
    (z % 2 = 0 → (z * z) % 4 = 0) ∧ (z % 2 ≠ 0 → (z * z) % 4 = 1) := by
  refine ⟨?_, ?_⟩
  · intro hev
    let q := z / 2
    have hz : z = 2 * q := by dsimp [q]; omega
    have hsq : z * z = 4 * (q * q) := by rw [hz]; grind
    omega
  · intro hodd
    let q := z / 2
    have hz : z = 2 * q + 1 := by dsimp [q]; omega
    have hsq : z * z = 4 * (q * q + q) + 1 := by rw [hz]; grind
    omega

/-- Infinite-descent theorem over all dyadic scales `s ∈ ℕ`:
    `x0^2 + x3^2 = 4^s` over `ℤ` forces `x0 * x3 = 0` (no mixed `1 + AB` unit-norm dyadic rotor). -/
theorem dyadic_sum_two_squares_eq_pow4 : ∀ (s : Nat) (x0 x3 : Int),
    x0 * x0 + x3 * x3 = (4 ^ s : Int) → x0 * x3 = 0
  | 0, x0, x3, h => by
    rcases int_sum_two_squares_eq_one x0 x3 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rfl
  | s + 1, x0, x3, h => by
    rw [Int.pow_succ] at h
    have hm4 : (x0 * x0 + x3 * x3) % 4 = 0 := by omega
    have sq0 := int_sq_mod4 x0
    have sq3 := int_sq_mod4 x3
    by_cases h0 : x0 % 2 = 0 <;> by_cases h3 : x3 % 2 = 0
    · let y0 := x0 / 2
      let y3 := x3 / 2
      have hx0 : x0 = 2 * y0 := by dsimp [y0]; omega
      have hx3 : x3 = 2 * y3 := by dsimp [y3]; omega
      have hsub : y0 * y0 + y3 * y3 = (4 ^ s : Int) := by
        have h4 : 4 * (y0 * y0 + y3 * y3) = x0 * x0 + x3 * x3 := by rw [hx0, hx3]; grind
        omega
      have ih := dyadic_sum_two_squares_eq_pow4 s y0 y3 hsub
      rw [hx0, hx3]
      grind
    · have r0 := sq0.1 h0; have r3 := sq3.2 h3; omega
    · have r0 := sq0.2 h0; have r3 := sq3.1 h3; omega
    · have r0 := sq0.2 h0; have r3 := sq3.2 h3; omega

-- ============================================================================
-- 2. Dyadic Norm Conservation of 3D `W_3^t` vs Exponential Decay of Async `U`
-- ============================================================================

abbrev Cl4Fn := Nat → Int

def cl4ToFn (v : Cl4) : Cl4Fn := fun m => if m < 16 then v.getD m 0 else 0

def cl4FnMul (x y : Cl4Fn) : Cl4Fn := fun m =>
  if m < 16 then
    cl4BasisSign 0 m * x 0 * y m +
    cl4BasisSign 1 (1 ^^^ m) * x 1 * y (1 ^^^ m) +
    cl4BasisSign 2 (2 ^^^ m) * x 2 * y (2 ^^^ m) +
    cl4BasisSign 3 (3 ^^^ m) * x 3 * y (3 ^^^ m) +
    cl4BasisSign 4 (4 ^^^ m) * x 4 * y (4 ^^^ m) +
    cl4BasisSign 5 (5 ^^^ m) * x 5 * y (5 ^^^ m) +
    cl4BasisSign 6 (6 ^^^ m) * x 6 * y (6 ^^^ m) +
    cl4BasisSign 7 (7 ^^^ m) * x 7 * y (7 ^^^ m) +
    cl4BasisSign 8 (8 ^^^ m) * x 8 * y (8 ^^^ m) +
    cl4BasisSign 9 (9 ^^^ m) * x 9 * y (9 ^^^ m) +
    cl4BasisSign 10 (10 ^^^ m) * x 10 * y (10 ^^^ m) +
    cl4BasisSign 11 (11 ^^^ m) * x 11 * y (11 ^^^ m) +
    cl4BasisSign 12 (12 ^^^ m) * x 12 * y (12 ^^^ m) +
    cl4BasisSign 13 (13 ^^^ m) * x 13 * y (13 ^^^ m) +
    cl4BasisSign 14 (14 ^^^ m) * x 14 * y (14 ^^^ m) +
    cl4BasisSign 15 (15 ^^^ m) * x 15 * y (15 ^^^ m)
  else 0

def fnGenA : Cl4Fn := fun m => if m = 1 then 1 else 0

/-- Every dyadic `{1, AB}` rotor `(x0 + x3 AB) / 2^s` with non-zero axis-mixing (`x0 * x3 ≠ 0`)
    has strictly non-unit dyadic norm (`x0^2 + x3^2 < 4^s ∨ 4^s < x0^2 + x3^2`), and conversely
    every unit-norm dyadic `{1, AB}` rotor has zero `B`-component on `(x0 + x3 AB) A (x0 - x3 AB)`. -/
theorem dyadic_plane_rotor_cannot_turn_a_to_b (s : Nat) (x0 x3 : Int) :
    (x0 * x0 + x3 * x3 = (4 ^ s : Int) →
      let R : Cl4Fn := fun m => if m = 0 then x0 else if m = 3 then x3 else 0
      let Rbar : Cl4Fn := fun m => if m = 0 then x0 else if m = 3 then -x3 else 0
      cl4FnMul (cl4FnMul R fnGenA) Rbar 2 = 0) ∧
    (x0 * x3 ≠ 0 → x0 * x0 + x3 * x3 < (4 ^ s : Int) ∨ (4 ^ s : Int) < x0 * x0 + x3 * x3) := by
  refine ⟨?_, ?_⟩
  · intro hUnit
    have hprod := dyadic_sum_two_squares_eq_pow4 s x0 x3 hUnit
    dsimp [cl4FnMul, fnGenA, cl4BasisSign, popcnt4]
    grind
  · intro hne
    have hnot : x0 * x0 + x3 * x3 ≠ (4 ^ s : Int) :=
      fun heq => hne (dyadic_sum_two_squares_eq_pow4 s x0 x3 heq)
    omega

def cl4FnNormSq (x : Cl4Fn) : Int :=
  x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 +
  x 4 * x 4 + x 5 * x 5 + x 6 * x 6 + x 7 * x 7 +
  x 8 * x 8 + x 9 * x 9 + x 10 * x 10 + x 11 * x 11 +
  x 12 * x 12 + x 13 * x 13 + x 14 * x 14 + x 15 * x 15

theorem cl4FnNormSq_nonneg (x : Cl4Fn) : 0 ≤ cl4FnNormSq x := by
  unfold cl4FnNormSq
  have s0 := int_sq_nonneg (x 0); have s1 := int_sq_nonneg (x 1)
  have s2 := int_sq_nonneg (x 2); have s3 := int_sq_nonneg (x 3)
  have s4 := int_sq_nonneg (x 4); have s5 := int_sq_nonneg (x 5)
  have s6 := int_sq_nonneg (x 6); have s7 := int_sq_nonneg (x 7)
  have s8 := int_sq_nonneg (x 8); have s9 := int_sq_nonneg (x 9)
  have s10 := int_sq_nonneg (x 10); have s11 := int_sq_nonneg (x 11)
  have s12 := int_sq_nonneg (x 12); have s13 := int_sq_nonneg (x 13)
  have s14 := int_sq_nonneg (x 14); have s15 := int_sq_nonneg (x 15)
  omega

def fnOne : Cl4Fn := fun m => if m = 0 then 1 else 0
def fnTwoW3 : Cl4Fn := fun m => if m < 4 then 1 else 0
def fnPlaneAB : Cl4Fn := fun m => if m = 0 ∨ m = 3 then 1 else 0
def fnTwoU : Cl4Fn := fun m => if m = 0 ∨ m = 3 ∨ m = 12 ∨ m = 15 then 1 else 0
def fnTwoUInv : Cl4Fn := fun m =>
  if m = 0 ∨ m = 15 then 1 else if m = 3 ∨ m = 12 then -1 else 0

theorem fn_defs_match_cl4 :
    ((List.range 16).all fun m =>
      (fnOne m == cl4ToFn cl4One m) &&
      (fnGenA m == cl4ToFn genA m) &&
      (fnTwoW3 m == cl4ToFn twoW3 m) &&
      (fnPlaneAB m == cl4ToFn (cl4Add cl4One genAB) m) &&
      (fnTwoU m == cl4ToFn twoU m) &&
      (fnTwoUInv m == cl4ToFn twoUInv m)) = true := by
  decide

/-- Exact basis-multiplication agreement between `cl4FnMul` and `cl4Mul` on all `16 × 16` pairs. -/
theorem cl4ToFn_mul_basis_hom :
    ((List.range 16).all fun m1 =>
      (List.range 16).all fun m2 =>
        (List.range 16).all fun m =>
          cl4FnMul (cl4ToFn (cl4Basis m1 1)) (cl4ToFn (cl4Basis m2 1)) m ==
            cl4ToFn (cl4Mul (cl4Basis m1 1) (cl4Basis m2 1)) m) = true := by
  decide

abbrev DyadicFn := Cl4Fn × Nat

def dyadicFnMul (x y : DyadicFn) : DyadicFn :=
  (cl4FnMul x.1 y.1, x.2 + y.2)

def dyadicFnPow (x : DyadicFn) : Nat → DyadicFn
  | 0 => (fnOne, 0)
  | n + 1 => dyadicFnMul (dyadicFnPow x n) x

theorem w3_step_preserves_3d_cell_and_quadruples_norm (x : Cl4Fn)
    (hCell : ∀ m, 4 ≤ m → x m = 0) :
    (∀ m, 4 ≤ m → cl4FnMul x fnTwoW3 m = 0) ∧
    cl4FnNormSq (cl4FnMul x fnTwoW3) = 4 * cl4FnNormSq x := by
  have z4 := hCell 4 (by omega); have z5 := hCell 5 (by omega)
  have z6 := hCell 6 (by omega); have z7 := hCell 7 (by omega)
  have z8 := hCell 8 (by omega); have z9 := hCell 9 (by omega)
  have z10 := hCell 10 (by omega); have z11 := hCell 11 (by omega)
  have z12 := hCell 12 (by omega); have z13 := hCell 13 (by omega)
  have z14 := hCell 14 (by omega); have z15 := hCell 15 (by omega)
  have hOutZero : ∀ m, 4 ≤ m → cl4FnMul x fnTwoW3 m = 0 := by
    intro m hm
    by_cases hlt : m < 16
    · have hc : m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨
                m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp [cl4FnMul, fnTwoW3, cl4BasisSign, popcnt4];
         rw [z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15]; omega)
    · simp [cl4FnMul, hlt]
  have o0 : cl4FnMul x fnTwoW3 0 = x 0 - x 1 - x 2 - x 3 := by
    dsimp [cl4FnMul, fnTwoW3, cl4BasisSign, popcnt4]
    rw [z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15]; omega
  have o1 : cl4FnMul x fnTwoW3 1 = x 0 + x 1 + x 2 - x 3 := by
    dsimp [cl4FnMul, fnTwoW3, cl4BasisSign, popcnt4]
    rw [z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15]; omega
  have o2 : cl4FnMul x fnTwoW3 2 = x 0 - x 1 + x 2 + x 3 := by
    dsimp [cl4FnMul, fnTwoW3, cl4BasisSign, popcnt4]
    rw [z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15]; omega
  have o3 : cl4FnMul x fnTwoW3 3 = x 0 + x 1 - x 2 + x 3 := by
    dsimp [cl4FnMul, fnTwoW3, cl4BasisSign, popcnt4]
    rw [z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15]; omega
  refine ⟨hOutZero, ?_⟩
  unfold cl4FnNormSq
  rw [o0, o1, o2, o3,
      hOutZero 4 (by omega), hOutZero 5 (by omega), hOutZero 6 (by omega), hOutZero 7 (by omega),
      hOutZero 8 (by omega), hOutZero 9 (by omega), hOutZero 10 (by omega), hOutZero 11 (by omega),
      hOutZero 12 (by omega), hOutZero 13 (by omega), hOutZero 14 (by omega), hOutZero 15 (by omega),
      z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15]
  grind

theorem hurwitz_w3_conserves_unit_norm_all_t (t : Nat) :
    let wt := dyadicFnPow (fnTwoW3, 1) t
    wt.2 = t ∧
    (∀ m, 4 ≤ m → wt.1 m = 0) ∧
    cl4FnNormSq wt.1 = (4 ^ t : Int) := by
  induction t with
  | zero =>
    refine ⟨rfl, fun m hm => by simp [dyadicFnPow, fnOne]; omega, by decide⟩
  | succ t ih =>
    rcases ih with ⟨hsh, hcell, hnorm⟩
    rcases w3_step_preserves_3d_cell_and_quadruples_norm (dyadicFnPow (fnTwoW3, 1) t).1 hcell with
      ⟨hcell', hnorm'⟩
    refine ⟨by simp [dyadicFnPow, dyadicFnMul, hsh], hcell', ?_⟩
    simp only [dyadicFnPow, dyadicFnMul]
    rw [hnorm', hnorm, Int.pow_succ]
    grind

def inEvenSplitSubalg (x : Cl4Fn) : Prop :=
  ∀ m, m ≠ 0 → m ≠ 3 → m ≠ 12 → m ≠ 15 → x m = 0

theorem u_sync_vs_async_norm_steps (x : Cl4Fn) (hSub : inEvenSplitSubalg x) :
    (inEvenSplitSubalg (cl4FnMul x fnTwoU) ∧
     cl4FnNormSq (cl4FnMul x fnTwoU) = 4 * cl4FnNormSq x) ∧
    (inEvenSplitSubalg (cl4FnMul x fnPlaneAB) ∧
     cl4FnNormSq (cl4FnMul x fnPlaneAB) = 2 * cl4FnNormSq x) := by
  have z1 := hSub 1 (by omega) (by omega) (by omega) (by omega)
  have z2 := hSub 2 (by omega) (by omega) (by omega) (by omega)
  have z4 := hSub 4 (by omega) (by omega) (by omega) (by omega)
  have z5 := hSub 5 (by omega) (by omega) (by omega) (by omega)
  have z6 := hSub 6 (by omega) (by omega) (by omega) (by omega)
  have z7 := hSub 7 (by omega) (by omega) (by omega) (by omega)
  have z8 := hSub 8 (by omega) (by omega) (by omega) (by omega)
  have z9 := hSub 9 (by omega) (by omega) (by omega) (by omega)
  have z10 := hSub 10 (by omega) (by omega) (by omega) (by omega)
  have z11 := hSub 11 (by omega) (by omega) (by omega) (by omega)
  have z13 := hSub 13 (by omega) (by omega) (by omega) (by omega)
  have z14 := hSub 14 (by omega) (by omega) (by omega) (by omega)
  have hSubU : inEvenSplitSubalg (cl4FnMul x fnTwoU) := by
    intro m h0 h3 h12 h15
    by_cases hlt : m < 16
    · have hc : m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨
                m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 13 ∨ m = 14 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp [cl4FnMul, fnTwoU, cl4BasisSign, popcnt4];
         rw [z1, z2, z4, z5, z6, z7, z8, z9, z10, z11, z13, z14]; omega)
    · simp [cl4FnMul, hlt]
  have hSubP : inEvenSplitSubalg (cl4FnMul x fnPlaneAB) := by
    intro m h0 h3 h12 h15
    by_cases hlt : m < 16
    · have hc : m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨
                m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 13 ∨ m = 14 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp [cl4FnMul, fnPlaneAB, cl4BasisSign, popcnt4];
         rw [z1, z2, z4, z5, z6, z7, z8, z9, z10, z11, z13, z14]; omega)
    · simp [cl4FnMul, hlt]
  have u0 : cl4FnMul x fnTwoU 0 = x 0 - x 3 - x 12 + x 15 := by
    dsimp [cl4FnMul, fnTwoU, cl4BasisSign, popcnt4]
    rw [z1, z2, z4, z5, z6, z7, z8, z9, z10, z11, z13, z14]; omega
  have u3 : cl4FnMul x fnTwoU 3 = x 0 + x 3 - x 12 - x 15 := by
    dsimp [cl4FnMul, fnTwoU, cl4BasisSign, popcnt4]
    rw [z1, z2, z4, z5, z6, z7, z8, z9, z10, z11, z13, z14]; omega
  have u12 : cl4FnMul x fnTwoU 12 = x 0 - x 3 + x 12 - x 15 := by
    dsimp [cl4FnMul, fnTwoU, cl4BasisSign, popcnt4]
    rw [z1, z2, z4, z5, z6, z7, z8, z9, z10, z11, z13, z14]; omega
  have u15 : cl4FnMul x fnTwoU 15 = x 0 + x 3 + x 12 + x 15 := by
    dsimp [cl4FnMul, fnTwoU, cl4BasisSign, popcnt4]
    rw [z1, z2, z4, z5, z6, z7, z8, z9, z10, z11, z13, z14]; omega
  have p0 : cl4FnMul x fnPlaneAB 0 = x 0 - x 3 := by
    dsimp [cl4FnMul, fnPlaneAB, cl4BasisSign, popcnt4]
    rw [z1, z2, z4, z5, z6, z7, z8, z9, z10, z11, z13, z14]; omega
  have p3 : cl4FnMul x fnPlaneAB 3 = x 0 + x 3 := by
    dsimp [cl4FnMul, fnPlaneAB, cl4BasisSign, popcnt4]
    rw [z1, z2, z4, z5, z6, z7, z8, z9, z10, z11, z13, z14]; omega
  have p12 : cl4FnMul x fnPlaneAB 12 = x 12 - x 15 := by
    dsimp [cl4FnMul, fnPlaneAB, cl4BasisSign, popcnt4]
    rw [z1, z2, z4, z5, z6, z7, z8, z9, z10, z11, z13, z14]; omega
  have p15 : cl4FnMul x fnPlaneAB 15 = x 12 + x 15 := by
    dsimp [cl4FnMul, fnPlaneAB, cl4BasisSign, popcnt4]
    rw [z1, z2, z4, z5, z6, z7, z8, z9, z10, z11, z13, z14]; omega
  refine ⟨⟨hSubU, ?_⟩, ⟨hSubP, ?_⟩⟩
  · unfold cl4FnNormSq
    rw [u0, u3, u12, u15,
        hSubU 1 (by omega) (by omega) (by omega) (by omega),
        hSubU 2 (by omega) (by omega) (by omega) (by omega),
        hSubU 4 (by omega) (by omega) (by omega) (by omega),
        hSubU 5 (by omega) (by omega) (by omega) (by omega),
        hSubU 6 (by omega) (by omega) (by omega) (by omega),
        hSubU 7 (by omega) (by omega) (by omega) (by omega),
        hSubU 8 (by omega) (by omega) (by omega) (by omega),
        hSubU 9 (by omega) (by omega) (by omega) (by omega),
        hSubU 10 (by omega) (by omega) (by omega) (by omega),
        hSubU 11 (by omega) (by omega) (by omega) (by omega),
        hSubU 13 (by omega) (by omega) (by omega) (by omega),
        hSubU 14 (by omega) (by omega) (by omega) (by omega),
        z1, z2, z4, z5, z6, z7, z8, z9, z10, z11, z13, z14]
    grind
  · unfold cl4FnNormSq
    rw [p0, p3, p12, p15,
        hSubP 1 (by omega) (by omega) (by omega) (by omega),
        hSubP 2 (by omega) (by omega) (by omega) (by omega),
        hSubP 4 (by omega) (by omega) (by omega) (by omega),
        hSubP 5 (by omega) (by omega) (by omega) (by omega),
        hSubP 6 (by omega) (by omega) (by omega) (by omega),
        hSubP 7 (by omega) (by omega) (by omega) (by omega),
        hSubP 8 (by omega) (by omega) (by omega) (by omega),
        hSubP 9 (by omega) (by omega) (by omega) (by omega),
        hSubP 10 (by omega) (by omega) (by omega) (by omega),
        hSubP 11 (by omega) (by omega) (by omega) (by omega),
        hSubP 13 (by omega) (by omega) (by omega) (by omega),
        hSubP 14 (by omega) (by omega) (by omega) (by omega),
        z1, z2, z4, z5, z6, z7, z8, z9, z10, z11, z13, z14]
    grind

def asyncEvolutionU (t : Nat) : Nat → DyadicFn
  | 0 => dyadicFnPow (fnTwoU, 1) t
  | d + 1 => dyadicFnMul (asyncEvolutionU t d) (fnPlaneAB, 1)

theorem sync_u_pow_norm_and_subalg (t : Nat) :
    let ut := dyadicFnPow (fnTwoU, 1) t
    ut.2 = t ∧ inEvenSplitSubalg ut.1 ∧ cl4FnNormSq ut.1 = (4 ^ t : Int) := by
  induction t with
  | zero =>
    refine ⟨rfl, ?_, by decide⟩
    intro m h0 _ _ _
    simp [dyadicFnPow, fnOne, h0]
  | succ t ih =>
    rcases ih with ⟨hsh, hsub, hnorm⟩
    have step := (u_sync_vs_async_norm_steps (dyadicFnPow (fnTwoU, 1) t).1 hsub).1
    refine ⟨by simp [dyadicFnPow, dyadicFnMul, hsh], step.1, ?_⟩
    simp only [dyadicFnPow, dyadicFnMul]
    rw [step.2, hnorm, Int.pow_succ]
    grind

theorem int_pow4_pos : ∀ (n : Nat), 0 < (4 ^ n : Int)
  | 0 => by decide
  | k + 1 => by
    have hk := int_pow4_pos k
    rw [Int.pow_succ]
    omega

theorem int_pow2_ge_two : ∀ (n : Nat), (2 : Int) ≤ (2 ^ (n + 1) : Int)
  | 0 => by decide
  | k + 1 => by
    have hk := int_pow2_ge_two k
    rw [Int.pow_succ]
    omega

theorem async_u_norm_decays_as_inv_pow2 (t d : Nat) :
    let st := asyncEvolutionU t d
    st.2 = t + d ∧
    inEvenSplitSubalg st.1 ∧
    (2 ^ d : Int) * cl4FnNormSq st.1 = (4 ^ (t + d) : Int) ∧
    (1 ≤ d → cl4FnNormSq st.1 < (4 ^ st.2 : Int)) := by
  induction d with
  | zero =>
    rcases sync_u_pow_norm_and_subalg t with ⟨hsh, hsub, hnorm⟩
    refine ⟨by simp [asyncEvolutionU, hsh], hsub, ?_, fun hd => by omega⟩
    simp [asyncEvolutionU, hnorm]
  | succ d ih =>
    rcases ih with ⟨hsh, hsub, hlaw, _⟩
    have step := (u_sync_vs_async_norm_steps (asyncEvolutionU t d).1 hsub).2
    have hsh' : (asyncEvolutionU t (d + 1)).2 = t + (d + 1) := by
      simp [asyncEvolutionU, dyadicFnMul, hsh]; omega
    have hlaw' : (2 ^ (d + 1) : Int) * cl4FnNormSq (asyncEvolutionU t (d + 1)).1 =
        (4 ^ (t + (d + 1)) : Int) := by
      simp only [asyncEvolutionU, dyadicFnMul]
      rw [step.2]
      have hp2 : (2 ^ (d + 1) : Int) = (2 ^ d : Int) * 2 := by rw [Int.pow_succ]
      have hp4 : (4 ^ (t + (d + 1)) : Int) = (4 ^ (t + d) : Int) * 4 := by
        rw [show t + (d + 1) = (t + d) + 1 by omega, Int.pow_succ]
      rw [hp2, hp4]
      grind
    refine ⟨hsh', step.1, hlaw', ?_⟩
    intro _
    rw [hsh']
    have h4pos := int_pow4_pos (t + (d + 1))
    have h2ge := int_pow2_ge_two d
    have hnonneg := cl4FnNormSq_nonneg (asyncEvolutionU t (d + 1)).1
    have hposNorm : 0 < cl4FnNormSq (asyncEvolutionU t (d + 1)).1 :=
      Classical.byContradiction fun hnot => by
        have heq0 : cl4FnNormSq (asyncEvolutionU t (d + 1)).1 = 0 := by omega
        rw [heq0, Int.mul_zero] at hlaw'
        omega
    have h2le : 2 * cl4FnNormSq (asyncEvolutionU t (d + 1)).1 ≤
        (2 ^ (d + 1) : Int) * cl4FnNormSq (asyncEvolutionU t (d + 1)).1 :=
      Int.mul_le_mul_of_nonneg_right h2ge hnonneg
    omega

-- ============================================================================
-- 3. Observable Trajectory Rank Collapse Along Synchronous `U` (`rank_traj ≤ 2`)
-- ============================================================================

def fnVec4 (a b c d : Int) : Cl4Fn := fun m =>
  if m = 1 then a else if m = 2 then b else if m = 4 then c else if m = 8 then d else 0

def conjStepTwoU (v : Cl4Fn) : Cl4Fn :=
  cl4FnMul (cl4FnMul fnTwoU v) fnTwoUInv

def conjIterTwoU (v : Cl4Fn) : Nat → Cl4Fn
  | 0 => v
  | t + 1 => conjStepTwoU (conjIterTwoU v t)

theorem cl4FnMul_scale_right (x : Cl4Fn) (k : Int) (y : Cl4Fn) :
    cl4FnMul x (fun m => k * y m) = fun m => k * cl4FnMul x y m := by
  funext m
  by_cases hlt : m < 16
  · simp only [cl4FnMul, hlt, ↓reduceIte]
    grind
  · simp [cl4FnMul, hlt]

theorem cl4FnMul_scale_left (k : Int) (x y : Cl4Fn) :
    cl4FnMul (fun m => k * x m) y = fun m => k * cl4FnMul x y m := by
  funext m
  by_cases hlt : m < 16
  · simp only [cl4FnMul, hlt, ↓reduceIte]
    grind
  · simp [cl4FnMul, hlt]

theorem conjStepTwoU_scale (k : Int) (v : Cl4Fn) :
    conjStepTwoU (fun m => k * v m) = fun m => k * conjStepTwoU v m := by
  dsimp [conjStepTwoU]
  rw [cl4FnMul_scale_right, cl4FnMul_scale_left]

theorem conjStepTwoU_vec4 (a b c d : Int) :
    conjStepTwoU (fnVec4 a b c d) = fun m => 4 * fnVec4 (-b) a (-d) c m := by
  funext m
  by_cases hlt : m < 16
  · have hc : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨
              m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp [conjStepTwoU, cl4FnMul, fnTwoU, fnTwoUInv, fnVec4, cl4BasisSign, popcnt4]; omega)
  · have h1 : m ≠ 1 := by omega
    have h2 : m ≠ 2 := by omega
    have h4 : m ≠ 4 := by omega
    have h8 : m ≠ 8 := by omega
    simp [conjStepTwoU, cl4FnMul, fnVec4, hlt, h1, h2, h4, h8]

def orbitVecU (a b c d : Int) (t : Nat) : Nat → Int :=
  match t % 4 with
  | 0 => fun i => match i with | 0 => a  | 1 => b  | 2 => c  | _ => d
  | 1 => fun i => match i with | 0 => -b | 1 => a  | 2 => -d | _ => c
  | 2 => fun i => match i with | 0 => -a | 1 => -b | 2 => -c | _ => -d
  | _ => fun i => match i with | 0 => b  | 1 => -a | 2 => d  | _ => -c

/-- Exact Clifford-conjugation bridge: `t` iterations of `(twoU) V (twoUInv)` on
    `V(0) = a A + b B + c C + d D` equal `4^t` times `orbitVecU a b c d t` for **all** `t ∈ ℕ`. -/
theorem conjIterTwoU_eq_orbitVecU : ∀ (a b c d : Int) (t : Nat),
    conjIterTwoU (fnVec4 a b c d) t =
      fun m => (4 ^ t : Int) *
        fnVec4 (orbitVecU a b c d t 0) (orbitVecU a b c d t 1)
               (orbitVecU a b c d t 2) (orbitVecU a b c d t 3) m
  | a, b, c, d, 0 => by
    funext m
    simp [conjIterTwoU, orbitVecU]
  | a, b, c, d, t + 1 => by
    simp only [conjIterTwoU, conjIterTwoU_eq_orbitVecU a b c d t, conjStepTwoU_scale,
               conjStepTwoU_vec4]
    funext m
    have hpow : (4 ^ (t + 1) : Int) = (4 ^ t : Int) * 4 := by rw [Int.pow_succ]
    rw [hpow]
    have hrem : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
    rcases hrem with hr | hr | hr | hr
    · have hr' : (t + 1) % 4 = 1 := by omega
      simp [orbitVecU, hr, hr']; grind
    · have hr' : (t + 1) % 4 = 2 := by omega
      simp [orbitVecU, hr, hr']; grind
    · have hr' : (t + 1) % 4 = 3 := by omega
      have hne0 : (t + 1) % 4 ≠ 0 := by omega
      have hne1 : (t + 1) % 4 ≠ 1 := by omega
      have hne2 : (t + 1) % 4 ≠ 2 := by omega
      simp [orbitVecU, hr, hr']; grind
    · have hr' : (t + 1) % 4 = 0 := by omega
      have hne0 : t % 4 ≠ 0 := by omega
      have hne1 : t % 4 ≠ 1 := by omega
      have hne2 : t % 4 ≠ 2 := by omega
      simp [orbitVecU, hr, hr']; grind

/-- Positive 3D contrast: along `W_3`'s period-3 conjugation orbit of `A` (`A ↦ 4 B ↦ 16 AB` in
    scaled integer coordinates), the `3 × 3` matrix of basis coordinates `(m = 1, 2, 3)` at
    `t = 0, 1, 2` has determinant `1 * 4 * 16 = 64 ≠ 0` (`det = 1` after `4^t` normalization,
    full observable trajectory rank `3`). -/
theorem w3_orbit_trajectory_full_rank_3 :
    let v0 := genA
    let v1 := cl4Mul (cl4Mul twoW3 v0) twoW3Inv
    let v2 := cl4Mul (cl4Mul twoW3 v1) twoW3Inv
    det3
      (v0.getD 1 0) (v0.getD 2 0) (v0.getD 3 0)
      (v1.getD 1 0) (v1.getD 2 0) (v1.getD 3 0)
      (v2.getD 1 0) (v2.getD 2 0) (v2.getD 3 0) = 64 := by
  decide

def evalLinearObs (w0 w1 w2 w3 : Int) (orb : Nat → Nat → Int) (t : Nat) : Int :=
  w0 * orb t 0 + w1 * orb t 1 + w2 * orb t 2 + w3 * orb t 3

theorem orbit_u_half_period_antisymmetry (w0 w1 w2 w3 a b c d : Int) :
    evalLinearObs w0 w1 w2 w3 (orbitVecU a b c d) 2 =
      - evalLinearObs w0 w1 w2 w3 (orbitVecU a b c d) 0 ∧
    evalLinearObs w0 w1 w2 w3 (orbitVecU a b c d) 3 =
      - evalLinearObs w0 w1 w2 w3 (orbitVecU a b c d) 1 := by
  dsimp [evalLinearObs, orbitVecU]
  refine ⟨by grind, by grind⟩

theorem u_trajectory_three_series_dependent (y0 y1 y2 : Nat → Int)
    (hy0 : y0 2 = - y0 0 ∧ y0 3 = - y0 1)
    (hy1 : y1 2 = - y1 0 ∧ y1 3 = - y1 1)
    (hy2 : y2 2 = - y2 0 ∧ y2 3 = - y2 1) :
    ∃ (c0 c1 c2 : Int),
      (c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0) ∧
      ∀ t, t < 4 → c0 * y0 t + c1 * y1 t + c2 * y2 t = 0 := by
  by_cases h0_zero : y0 0 = 0 ∧ y0 1 = 0
  · refine ⟨1, 0, 0, Or.inl (by decide), ?_⟩
    intro t ht
    have htc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases htc with rfl | rfl | rfl | rfl <;> omega
  · let det01 := y0 0 * y1 1 - y0 1 * y1 0
    by_cases hdet : det01 ≠ 0
    · refine ⟨y1 0 * y2 1 - y1 1 * y2 0, y2 0 * y0 1 - y2 1 * y0 0, det01, Or.inr (Or.inr hdet), ?_⟩
      intro t ht
      have htc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
      rcases htc with rfl | rfl | rfl | rfl
      · dsimp [det01]; grind
      · dsimp [det01]; grind
      · rw [hy0.1, hy1.1, hy2.1]; dsimp [det01]; grind
      · rw [hy0.2, hy1.2, hy2.2]; dsimp [det01]; grind
    · have hdet_eq : y0 0 * y1 1 - y0 1 * y1 0 = 0 := Classical.not_not.mp hdet
      by_cases ha0 : y0 0 ≠ 0
      · have hb_rel : (- y1 0) * y0 1 + y0 0 * y1 1 = 0 := by
          have hmul : y0 0 * ((- y1 0) * y0 1 + y0 0 * y1 1) = y0 0 * (y0 0 * y1 1 - y0 1 * y1 0) := by grind
          rw [hdet_eq, Int.mul_zero] at hmul
          rcases Int.mul_eq_zero.mp hmul with h1 | h2
          · exact False.elim (ha0 h1)
          · exact h2
        refine ⟨- y1 0, y0 0, 0, Or.inr (Or.inl ha0), ?_⟩
        intro t ht
        have htc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
        rcases htc with rfl | rfl | rfl | rfl
        · grind
        · grind
        · rw [hy0.1, hy1.1]; grind
        · rw [hy0.2, hy1.2]; grind
      · have ha0_eq : y0 0 = 0 := Classical.not_not.mp ha0
        have hb0 : y0 1 ≠ 0 := fun hb => h0_zero ⟨ha0_eq, hb⟩
        have ha1_eq : y1 0 = 0 := by
          rw [ha0_eq] at hdet_eq
          have hmul : y0 1 * y1 0 = 0 := by omega
          rcases Int.mul_eq_zero.mp hmul with h1 | h2
          · exact False.elim (hb0 h1)
          · exact h2
        refine ⟨- y1 1, y0 1, 0, Or.inr (Or.inl hb0), ?_⟩
        intro t ht
        have htc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
        rcases htc with rfl | rfl | rfl | rfl
        · rw [ha0_eq, ha1_eq]; omega
        · grind
        · rw [hy0.1, hy1.1, ha0_eq, ha1_eq]; omega
        · rw [hy0.2, hy1.2]; grind

def readVec4Obs (w0 w1 w2 w3 : Int) (v : Cl4Fn) : Int :=
  w0 * v 1 + w1 * v 2 + w2 * v 4 + w3 * v 8

theorem readVec4Obs_conjIterTwoU (w0 w1 w2 w3 a b c d : Int) (t : Nat) :
    readVec4Obs w0 w1 w2 w3 (conjIterTwoU (fnVec4 a b c d) t) =
      (4 ^ t : Int) * evalLinearObs w0 w1 w2 w3 (orbitVecU a b c d) (t % 4) := by
  rw [conjIterTwoU_eq_orbitVecU a b c d t]
  have hmod : ∀ i, orbitVecU a b c d t i = orbitVecU a b c d (t % 4) i := by
    intro i
    dsimp [orbitVecU]
    have hm : (t % 4) % 4 = t % 4 := by omega
    rw [hm]
  dsimp [readVec4Obs, evalLinearObs, fnVec4]
  rw [hmod 0, hmod 1, hmod 2, hmod 3]
  grind

/-- End-to-end 1-vector trajectory rank bound (`rank ≤ 2` for **all** `t ∈ ℕ`):
    for any initial 1-vector `V(0) = a A + b B + c C + d D` and **any three** linear observables
    on `span{A, B, C, D}`, there exists a non-zero integer combination `(c0, c1, c2) ≠ (0, 0, 0)`
    that vanishes identically along `conjIterTwoU (fnVec4 a b c d) t` for **every** `t ∈ ℕ`. -/
theorem conjIterTwoU_three_linear_obs_dependent_all_t
    (u0 u1 u2 u3 v0 v1 v2 v3 w0 w1 w2 w3 a b c d : Int) :
    ∃ (c0 c1 c2 : Int),
      (c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0) ∧
      ∀ t : Nat,
        c0 * readVec4Obs u0 u1 u2 u3 (conjIterTwoU (fnVec4 a b c d) t) +
        c1 * readVec4Obs v0 v1 v2 v3 (conjIterTwoU (fnVec4 a b c d) t) +
        c2 * readVec4Obs w0 w1 w2 w3 (conjIterTwoU (fnVec4 a b c d) t) = 0 := by
  let y0 := evalLinearObs u0 u1 u2 u3 (orbitVecU a b c d)
  let y1 := evalLinearObs v0 v1 v2 v3 (orbitVecU a b c d)
  let y2 := evalLinearObs w0 w1 w2 w3 (orbitVecU a b c d)
  rcases u_trajectory_three_series_dependent y0 y1 y2
      (orbit_u_half_period_antisymmetry u0 u1 u2 u3 a b c d)
      (orbit_u_half_period_antisymmetry v0 v1 v2 v3 a b c d)
      (orbit_u_half_period_antisymmetry w0 w1 w2 w3 a b c d) with
    ⟨c0, c1, c2, hne, hzero4⟩
  refine ⟨c0, c1, c2, hne, ?_⟩
  intro t
  rw [readVec4Obs_conjIterTwoU, readVec4Obs_conjIterTwoU, readVec4Obs_conjIterTwoU]
  have hlt : t % 4 < 4 := by omega
  have hz := hzero4 (t % 4) hlt
  dsimp [y0, y1, y2] at hz
  have hfactor :
      c0 * ((4 ^ t : Int) * evalLinearObs u0 u1 u2 u3 (orbitVecU a b c d) (t % 4)) +
      c1 * ((4 ^ t : Int) * evalLinearObs v0 v1 v2 v3 (orbitVecU a b c d) (t % 4)) +
      c2 * ((4 ^ t : Int) * evalLinearObs w0 w1 w2 w3 (orbitVecU a b c d) (t % 4)) =
      (4 ^ t : Int) * (
        c0 * evalLinearObs u0 u1 u2 u3 (orbitVecU a b c d) (t % 4) +
        c1 * evalLinearObs v0 v1 v2 v3 (orbitVecU a b c d) (t % 4) +
        c2 * evalLinearObs w0 w1 w2 w3 (orbitVecU a b c d) (t % 4)) := by
    grind
  rw [hfactor, hz, Int.mul_zero]

end Distinguishability
