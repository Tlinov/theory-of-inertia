import Distinguishability.UniversalSpinorVolume
import Distinguishability.AsyncDestructionOfU

namespace Distinguishability

/-!
# CyclicPhaseAndRingPacket: Double Return from Cyclic Order, Ring Uniqueness, and Minimal 3D Packets

Pure finite Boolean and integer formalization (zero unproved holes, standard Lean 4 kernel
foundations, integer arithmetic, zero trigonometric or continuum dependencies):

1. **Double Return Derived from Cyclic Order on `V_4` (`X^2 = -1` NOT Postulated):**
   - For any normalized 2-cocycle `ω` on `V_4 = {0, A, B, C}` (`C = A ⊕ B`) with pairwise
     antisymmetry `ω(x, y) ⊕ ω(y, x) = true` on distinct non-zero elements, associativity forces
     `ω(A, A) = true ⊕ ω(A, B) ⊕ ω(C, A)` (and cyclically for `B, C`), hence
     `ω(A, A) ⊕ ω(B, B) ⊕ ω(C, C) = true`.
   - Exhaustive classification of all `2^9 = 512` normalized tables on `V_4`: all `6` linear-order
     tables with double return suffer exactly `12 / 64` associativity violations, whereas **exactly
     `2` tables out of `512`** satisfy associativity + antisymmetry + cyclic `ℤ_3`-invariance
     (`A → B → C → A`), and both **automatically** satisfy `ω(A, A) = ω(B, B) = ω(C, C) = true` (`Q_8`).

2. **Universal Ceiling `dim_{𝔽_2} E ≤ 2` for Any `𝔽_2`-Bilinear Phase Law:**
   - For any `𝔽_2`-module `(V, ⊕, 0)` and any `𝔽_2`-bilinear form `ω : V → V → Bool` with
     `Q(x) = ω(x, x)` and `B(x, y) = ω(x, y) ⊕ ω(y, x)`, proves `Q(x ⊕ y) = Q(x) ⊕ Q(y) ⊕ B(x, y)`,
     central-extension associativity `(x, s)·(y, t) = (x ⊕ y, s ⊕ t ⊕ ω(x, y))`, and the universal
     impossibility of `3` generators whose `7` non-zero `𝔽_2`-combinations all satisfy `Q = true`
     (`B(a, b ⊕ c) = B(a, b) ⊕ B(a, c) = false` vs `true`).

3. **Directed Ring Law `ω_N(x, y) = popcnt(x ∧ rot_N⁻¹(y)) mod 2`, Uniqueness of `N = 3`, and `S_16` Automaton:**
   - Bilinearity, central-extension associativity, and shift invariance `ω_N(S x, S y) = ω_N(x, y)`
     and `d²(S x, S y) = d²(x, y)` on `BVec N` and its even-weight subspace `E_N` (`∀ N ∈ ℕ`).
   - `N = 2` degeneracy (`ω_2 = false` on `E_2`), `N = 4` complete commutativity (`B_4 = false` on
     all `E_4 × E_4`, zero `Q_8` subgroups), canonical `Q_8` on `N = 3` (whose order-3 shift `rot_3`
     is realized internally under superposition by conjugation with the Hurwitz rotor `W_3` / order-3
     element `-W_3`), and symbolic disproof `∀ N ≥ 4` via `x = e_0 ⊕ e_2 ∈ E_N` (`x ∧ rot_N⁻¹(x) = 0
     ⇒ ω_N(x, x) = false`), establishing **`N = 3` as the unique ring length `N ≥ 2` with universal
     double return on all non-zero elements of `E_N`**.
   - Collision-history automaton on the `16` unsigned states `Ω = BVec 3 × Bool`: deterministic
     bijections `T_x(q, s) = (q ⊕ x, s ⊕ oddPopcnt(x ∧ rot_3⁻¹(q)))` generate an exact `8`-element
     `Q_8` subgroup in `Sym(Ω)` from `{T_011, T_110}` under ordinary function composition `∘`
     (whereas any homomorphic parity sign `sgn(g h) = sgn(g) ⊕ sgn(h)` is necessarily symmetric).

4. **Minimal Translatable 3D Ring Packets (`∀ N ≥ 7`) and Exact Minimality (`5` Sites in `6` Ticks):**
   - Separation of algebraic `Q_8` and geometric volume: `∀ N ≥ 5`, `A = {0,1}, B = {2,3}` generates
     `Q_8` with `c = 0 ⇒ CM_4 = 0`, whereas `N = 5` (`(3,1,1)`, `CM_4 = 96`) and `N = 6` (`(2,2,2)`,
     `CM_4 = 256`) have positive volume.
   - Symbolic theorem `∀ N ≥ 7` and all shifts `S^k` (`∀ k ∈ ℕ`): the minimal translatable 3D packet
     `A = e_0 ⊕ e_2 ⊕ e_3 ⊕ e_5`, `B = e_1 ⊕ e_2`, `C = A ⊕ B` lies in `E_N`, generates `Q_8` under
     `ω_N`, and achieves `(a, b, c) = (1, 3, 1)` with `CM_4 = 96 > 0` (`V^2 = 1/3`).
   - Exact minimality: even weights force `a ≡ b ≡ c (mod 2)`, `(a, b, c) = (1, 1, 1)` cannot form
     `Q_8` on any ring `N ≥ 4` (so `a + b + c ≥ 5` globally for all `N ≥ 4`), and inside **any**
     contiguous window of `≤ 5` ticks without wrap-around on `N ≥ 7` (`∀ k ∈ ℕ`), **zero** pairs in
     `E_N` achieve both `Q_8` and `CM_4 > 0`.

5. **Two-Packet Overlap at `d = 2` on `N = 9`, Integer Schur Complement, and `Q_8 / Cl_{0,2}` Holonomy:**
   - Two minimal 3D packets on `N = 9` shifted by `2` ticks overlap in support and partially
     anticommute while keeping joint `6 × 6` Gram determinant `det6 G = 48 ≠ 0` and trivial integer
     kernel (`rank = 6`, encoding two coexisting composite periods on the approach curve).
   - Exact integer Schur-complement identity `det(G_4) = (det G_3) g_{33} - g^T adj(G_3) g`,
     orthogonal residual norm `‖(det G_3) x - ∑ c_j e_j‖² = (det G_3) · S_ℤ`, and loop holonomy
     in `Q_8 / Cl_{0,2}` (`U_γ v U_γ⁻¹ = v` for all `v` iff `U_γ ∈ {+1, -1}`).

6. **Active Causal Branching, `twoSiteBareStep ↔ χ_{-3}` Character Bridge, and Integer Gram Squeeze:**
   - **Active branching (`nextAction`, `activeBranchStep`):** choosing the outgoing pair impulse by
     the collision-trigger bit `s` makes `s` causally observable: histories `AB` and `BA` from any
     `(q_0, s_0)` land at the **same** unsigned ring occupancy `q`, yet select **opposite** future
     continuations (`s_{AB} ≠ s_{BA}`, diverging in unsigned ring occupancy on the very next step);
     double impulse `(T_x^[2])(q_0, s_0) = (q_0, !s_0)` inverts the continuation branch while
     returning `q_0`, and full state+branch return occurs at minimal period `4` (`T_x^[4] = id`).
   - **`twoSiteBareStep false true ↔ evenPair ↔ χ_{-3}(n)` (`∀ m, n ∈ ℕ`) vs `N = 5` breakdown:**
     pullback along `twoSiteBareStep false true` is `rot_3⁻¹`, `(s, evenPair a b)` matches `q8Mul`
     bit-for-bit, `n`-step encounter asymmetry along `advance (twoSiteBareStep false true) n` equals
     the completely multiplicative character `chiThree n ∈ {0, 1, -1}` (`chiThree (m * n) =
     chiThree m * chiThree n`), whereas on `N = 5` the coplanar `Q_8` pair `({0,1}, {2,3})` breaks
     multiplicativity (`D_5(4) = -1 ≠ D_5(2) * D_5(2) = 1`). Note honestly: `chiThree` measures
     only the unsigned `ℤ_3` cycle orientation (`period 3`) and neither reads the self-return
     diagonal `ω(x, x)` nor realizes the period-4 double return of `T_x`.
   - **Integer Gram Determinant Squeeze (`0 ≤ det G_4 < 1 ⇒ det G_4 = 0`):** on any four bit-tapes
     `v_0, v_1, v_2, v_3 : BVec N` (`∀ N ∈ ℕ`) with `det G_3 > 0`, `(det G_3) · det G_4` equals a
     sum of integer squares across the `N` bit positions, proving `0 ≤ det G_4` and forcing exact
     membership of `v_3` in the origin-anchored 3D rational linear span `span_ℚ{v_0, v_1, v_2}`
     (`det G_4 = 0`, `(det G_3) v_3 = ∑ r_i v_i` site-wise) from any strict bound `det G_4 < 1`.
   - **Open `pm` Scope:** self-assembly of extended commuting external networks (`[T_i, T_j] = 0`,
     echo-ball `Δ³ M = 8`) and dynamical persistence under multi-packet collisions belong to open
     experiments on the `pm` stand (hence we call the structure a *minimal translatable 3D packet*
     rather than a collision-stable wave).
-/

-- ============================================================================
-- 1. Double Return Derived from Cyclic Order on `V_4` (Without Postulating `X^2 = -1`)
-- ============================================================================

abbrev V4 := Bool × Bool

def v4Zero : V4 := (false, false)
def v4A : V4 := (true, false)
def v4B : V4 := (false, true)
def v4C : V4 := (true, true)

def v4Xor (x y : V4) : V4 := (xor x.1 y.1, xor x.2 y.2)

def v4Cycle (x : V4) : V4 :=
  match x with
  | (false, false) => (false, false)
  | (true, false) => (false, true)   -- A ↦ B
  | (false, true) => (true, true)    -- B ↦ C
  | (true, true) => (true, false)    -- C ↦ A

/-- Symbolic derivation of `ω(A, A)`, `ω(B, B)`, `ω(C, C)` from normalized 2-cocycle associativity
    and pairwise antisymmetry on `V_4`, **without** assuming `X^2 = -1`. -/
theorem v4_cocycle_diagonal_from_antisymmetry
    (ω : V4 → V4 → Bool)
    (hNorm : ∀ x : V4, ω v4Zero x = false ∧ ω x v4Zero = false)
    (hCocycle : ∀ x y z : V4,
      xor (ω x y) (ω (v4Xor x y) z) = xor (ω y z) (ω x (v4Xor y z)))
    (hAnti : ∀ x y : V4, x ≠ v4Zero → y ≠ v4Zero → x ≠ y → xor (ω x y) (ω y x) = true) :
    ω v4A v4A = xor true (xor (ω v4A v4B) (ω v4C v4A)) ∧
    ω v4B v4B = xor true (xor (ω v4B v4C) (ω v4A v4B)) ∧
    ω v4C v4C = xor true (xor (ω v4C v4A) (ω v4B v4C)) ∧
    xor (xor (ω v4A v4A) (ω v4B v4B)) (ω v4C v4C) = true := by
  have cA := hCocycle v4C v4A v4A
  have cB := hCocycle v4A v4B v4B
  have cC := hCocycle v4B v4C v4C
  have eCA : v4Xor v4C v4A = v4B := rfl
  have eAA : v4Xor v4A v4A = v4Zero := rfl
  have eAB : v4Xor v4A v4B = v4C := rfl
  have eBB : v4Xor v4B v4B = v4Zero := rfl
  have eBC : v4Xor v4B v4C = v4A := rfl
  have eCC : v4Xor v4C v4C = v4Zero := rfl
  rw [eCA, eAA, (hNorm v4C).2] at cA
  rw [eAB, eBB, (hNorm v4A).2] at cB
  rw [eBC, eCC, (hNorm v4B).2] at cC
  have aAB : xor (ω v4A v4B) (ω v4B v4A) = true := hAnti v4A v4B (by decide) (by decide) (by decide)
  have aBC : xor (ω v4B v4C) (ω v4C v4B) = true := hAnti v4B v4C (by decide) (by decide) (by decide)
  have aCA : xor (ω v4C v4A) (ω v4A v4C) = true := hAnti v4C v4A (by decide) (by decide) (by decide)
  have dA : ω v4A v4A = xor true (xor (ω v4A v4B) (ω v4C v4A)) := by
    revert cA aAB
    cases ω v4A v4A <;> cases ω v4A v4B <;> cases ω v4B v4A <;> cases ω v4C v4A <;>
      intro cA aAB <;> first | rfl | contradiction
  have dB : ω v4B v4B = xor true (xor (ω v4B v4C) (ω v4A v4B)) := by
    revert cB aBC
    cases ω v4B v4B <;> cases ω v4B v4C <;> cases ω v4C v4B <;> cases ω v4A v4B <;>
      intro cB aBC <;> first | rfl | contradiction
  have dC : ω v4C v4C = xor true (xor (ω v4C v4A) (ω v4B v4C)) := by
    revert cC aCA
    cases ω v4C v4C <;> cases ω v4C v4A <;> cases ω v4A v4C <;> cases ω v4B v4C <;>
      intro cC aCA <;> first | rfl | contradiction
  refine ⟨dA, dB, dC, ?_⟩
  rw [dA, dB, dC]
  cases ω v4A v4B <;> cases ω v4B v4C <;> cases ω v4C v4A <;> rfl

/-- Corollary: any normalized antisymmetric 2-cocycle on `V_4` with cyclic `ℤ_3` symmetry
    (`ω(A, B) = ω(B, C) = ω(C, A)`) **automatically** forces universal double return
    `ω(A, A) = ω(B, B) = ω(C, C) = true`. -/
theorem v4_cyclic_cocycle_forces_double_return
    (ω : V4 → V4 → Bool)
    (hNorm : ∀ x : V4, ω v4Zero x = false ∧ ω x v4Zero = false)
    (hCocycle : ∀ x y z : V4,
      xor (ω x y) (ω (v4Xor x y) z) = xor (ω y z) (ω x (v4Xor y z)))
    (hAnti : ∀ x y : V4, x ≠ v4Zero → y ≠ v4Zero → x ≠ y → xor (ω x y) (ω y x) = true)
    (hCyc1 : ω v4A v4B = ω v4B v4C)
    (hCyc2 : ω v4B v4C = ω v4C v4A) :
    ω v4A v4A = true ∧ ω v4B v4B = true ∧ ω v4C v4C = true := by
  rcases v4_cocycle_diagonal_from_antisymmetry ω hNorm hCocycle hAnti with ⟨dA, dB, dC, _⟩
  rw [dA, dB, dC, hCyc1, hCyc2]
  cases ω v4C v4A <;> decide

def allV4 : List V4 := [v4Zero, v4A, v4B, v4C]

def allBVec : (N : Nat) → List (BVec N)
  | 0 => [.nil]
  | N + 1 => (allBVec N).flatMap fun xs => [.cons false xs, .cons true xs]

def v4CocycleViolations (ω : V4 → V4 → Bool) : Nat :=
  (allV4.foldl (fun acc x =>
    allV4.foldl (fun acc2 y =>
      allV4.foldl (fun acc3 z =>
        if xor (ω x y) (ω (v4Xor x y) z) != xor (ω y z) (ω x (v4Xor y z)) then acc3 + 1 else acc3
      ) acc2
    ) acc
  ) 0)

def v4IsCocycle (ω : V4 → V4 → Bool) : Bool :=
  allV4.all fun x => allV4.all fun y => allV4.all fun z =>
    xor (ω x y) (ω (v4Xor x y) z) == xor (ω y z) (ω x (v4Xor y z))

def v4LinearOrderTable (rk : V4 → Nat) (x y : V4) : Bool :=
  if x == v4Zero || y == v4Zero then false
  else if x == y then true
  else decide (rk x < rk y)

def all6LinearRanks : List (V4 → Nat) :=
  [ fun x => match x with | (true, false) => 0 | (false, true) => 1 | (true, true) => 2 | _ => 3
  , fun x => match x with | (true, false) => 0 | (true, true) => 1 | (false, true) => 2 | _ => 3
  , fun x => match x with | (false, true) => 0 | (true, false) => 1 | (true, true) => 2 | _ => 3
  , fun x => match x with | (false, true) => 0 | (true, true) => 1 | (true, false) => 2 | _ => 3
  , fun x => match x with | (true, true) => 0 | (true, false) => 1 | (false, true) => 2 | _ => 3
  , fun x => match x with | (true, true) => 0 | (false, true) => 1 | (true, false) => 2 | _ => 3
  ]

def v4TableFromBits : List Bool → V4 → V4 → Bool
  | [t00, t01, t02, t10, t11, t12, t20, t21, t22], x, y =>
    match x, y with
    | (true, false), (true, false) => t00
    | (true, false), (false, true) => t01
    | (true, false), (true, true)  => t02
    | (false, true), (true, false) => t10
    | (false, true), (false, true) => t11
    | (false, true), (true, true)  => t12
    | (true, true),  (true, false) => t20
    | (true, true),  (false, true) => t21
    | (true, true),  (true, true)  => t22
    | _, _ => false
  | _, _, _ => false

def v4PassesCyclicCocycleFilter (bs : List Bool) : Bool :=
  let ω := v4TableFromBits bs
  let anti := (xor (ω v4A v4B) (ω v4B v4A)) &&
              (xor (ω v4B v4C) (ω v4C v4B)) &&
              (xor (ω v4C v4A) (ω v4A v4C))
  let z3 := (allV4.all fun x => allV4.all fun y => ω (v4Cycle x) (v4Cycle y) == ω x y)
  anti && z3 && v4IsCocycle ω

def foldBoolTree {α : Type} (leaf : List Bool → α) (comb : α → α → α) : Nat → List Bool → α
  | 0, acc => leaf acc
  | n + 1, acc => comb (foldBoolTree leaf comb n (false :: acc))
                       (foldBoolTree leaf comb n (true :: acc))

/-- Complete classification of all `2^9 = 512` normalized tables on `V_4`:
    1. Every one of the `6` linear orders with `ω(x, x) = true` violates associativity on
       **exactly `12` of the `64` triples** (`12 / 64`).
    2. Out of all `512` normalized tables (traversed via depth-9 binary tree `foldBoolTree` with
       **no** prior assumption on `ω(x, x)`), **exactly `2`** satisfy associativity + pairwise
       antisymmetry + cyclic `ℤ_3`-invariance (`v4Cycle`), and **both** automatically satisfy
       `ω(A, A) = ω(B, B) = ω(C, C) = true`. -/
theorem v4_all_512_tables_classification :
    ((all6LinearRanks.all fun rk => v4CocycleViolations (v4LinearOrderTable rk) == 12) &&
     (foldBoolTree (fun _ => 1) (· + ·) 9 [] == 512) &&
     (foldBoolTree (fun bs => if v4PassesCyclicCocycleFilter bs then 1 else 0) (· + ·) 9 [] == 2) &&
     (foldBoolTree (fun bs =>
        if v4PassesCyclicCocycleFilter bs then
          let ω := v4TableFromBits bs
          ω v4A v4A && ω v4B v4B && ω v4C v4C
        else true) (· && ·) 9 [])) = true := by
  decide

def v4BitsFromTable (ω : V4 → V4 → Bool) : List Bool :=
  [ ω v4A v4A, ω v4A v4B, ω v4A v4C
  , ω v4B v4A, ω v4B v4B, ω v4B v4C
  , ω v4C v4A, ω v4C v4B, ω v4C v4C ]

def v4Q8TablePosBits : List Bool :=
  [true, true, false, false, true, true, true, false, true]

def v4Q8TableNegBits : List Bool :=
  [true, false, true, true, true, false, false, true, true]

def v4Q8TablePos : V4 → V4 → Bool := v4TableFromBits v4Q8TablePosBits
def v4Q8TableNeg : V4 → V4 → Bool := v4TableFromBits v4Q8TableNegBits

theorem v4_normalized_table_roundtrip (ω : V4 → V4 → Bool)
    (hNorm : ∀ x : V4, ω v4Zero x = false ∧ ω x v4Zero = false) :
    (∀ x y : V4, v4TableFromBits (v4BitsFromTable ω) x y = ω x y) ∧
    (∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool,
      v4BitsFromTable (v4TableFromBits [b0, b1, b2, b3, b4, b5, b6, b7, b8]) =
        [b0, b1, b2, b3, b4, b5, b6, b7, b8]) := by
  refine ⟨?_, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  intro x y
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  cases x1 <;> cases x2 <;> cases y1 <;> cases y2
  · exact (hNorm v4Zero).1.symm
  · exact (hNorm v4B).1.symm
  · exact (hNorm v4A).1.symm
  · exact (hNorm v4C).1.symm
  · exact (hNorm v4B).2.symm
  · rfl
  · rfl
  · rfl
  · exact (hNorm v4A).2.symm
  · rfl
  · rfl
  · rfl
  · exact (hNorm v4C).2.symm
  · rfl
  · rfl
  · rfl

theorem foldBoolTree_and_step (leaf : List Bool → Bool) (n : Nat) (acc : List Bool)
    (h : foldBoolTree leaf (· && ·) (n + 1) acc = true) (b : Bool) :
    foldBoolTree leaf (· && ·) n (b :: acc) = true := by
  simp only [foldBoolTree, Bool.and_eq_true] at h
  cases b
  · exact h.1
  · exact h.2

theorem v4_tree_exact_two_q8_bits :
    (foldBoolTree (fun bs =>
      v4PassesCyclicCocycleFilter bs ==
        ((bs == v4Q8TablePosBits) || (bs == v4Q8TableNegBits)))
      (· && ·) 9 []) = true := by
  decide

/-- Function-level completeness theorem over **all** normalized `ω : V4 → V4 → Bool`
    (closing the encoding bridge from `foldBoolTree` / `v4TableFromBits` to arbitrary functions):
    a normalized `ω` satisfies associativity + pairwise antisymmetry + `ℤ_3` cyclic invariance
    **if and only if** `ω` coincides pointwise with `v4Q8TablePos` or `v4Q8TableNeg`, and both
    satisfy `ω(A, A) = ω(B, B) = ω(C, C) = true`. -/
theorem v4_normalized_function_cyclic_cocycle_iff_two_q8_tables
    (ω : V4 → V4 → Bool)
    (hNorm : ∀ x : V4, ω v4Zero x = false ∧ ω x v4Zero = false) :
    (v4PassesCyclicCocycleFilter (v4BitsFromTable ω) = true ↔
      ((∀ x y : V4, ω x y = v4Q8TablePos x y) ∨
       (∀ x y : V4, ω x y = v4Q8TableNeg x y))) ∧
    (v4Q8TablePos v4A v4A = true ∧ v4Q8TablePos v4B v4B = true ∧ v4Q8TablePos v4C v4C = true) ∧
    (v4Q8TableNeg v4A v4A = true ∧ v4Q8TableNeg v4B v4B = true ∧ v4Q8TableNeg v4C v4C = true) := by
  refine ⟨?_, by decide, by decide⟩
  have hRound := (v4_normalized_table_roundtrip ω hNorm).1
  let leaf : List Bool → Bool := fun bs =>
    v4PassesCyclicCocycleFilter bs ==
      ((bs == v4Q8TablePosBits) || (bs == v4Q8TableNegBits))
  have s8 := foldBoolTree_and_step leaf 8 [] v4_tree_exact_two_q8_bits (ω v4C v4C)
  have s7 := foldBoolTree_and_step leaf 7 _ s8 (ω v4C v4B)
  have s6 := foldBoolTree_and_step leaf 6 _ s7 (ω v4C v4A)
  have s5 := foldBoolTree_and_step leaf 5 _ s6 (ω v4B v4C)
  have s4 := foldBoolTree_and_step leaf 4 _ s5 (ω v4B v4B)
  have s3 := foldBoolTree_and_step leaf 3 _ s4 (ω v4B v4A)
  have s2 := foldBoolTree_and_step leaf 2 _ s3 (ω v4A v4C)
  have s1 := foldBoolTree_and_step leaf 1 _ s2 (ω v4A v4B)
  have s0 := foldBoolTree_and_step leaf 0 _ s1 (ω v4A v4A)
  dsimp [foldBoolTree, leaf] at s0
  change (v4PassesCyclicCocycleFilter (v4BitsFromTable ω) ==
    ((v4BitsFromTable ω == v4Q8TablePosBits) || (v4BitsFromTable ω == v4Q8TableNegBits))) = true at s0
  simp only [beq_iff_eq] at s0
  constructor
  · intro hPass
    rw [hPass] at s0
    have hOr : v4BitsFromTable ω = v4Q8TablePosBits ∨ v4BitsFromTable ω = v4Q8TableNegBits := by
      have s0' := s0.symm
      rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at s0'
      exact s0'
    rcases hOr with hPos | hNeg
    · exact Or.inl (fun x y => by rw [← hRound x y, hPos]; rfl)
    · exact Or.inr (fun x y => by rw [← hRound x y, hNeg]; rfl)
  · intro hTables
    rcases hTables with hPos | hNeg
    · have hBits : v4BitsFromTable ω = v4Q8TablePosBits := by
        dsimp [v4BitsFromTable]
        rw [hPos v4A v4A, hPos v4A v4B, hPos v4A v4C,
            hPos v4B v4A, hPos v4B v4B, hPos v4B v4C,
            hPos v4C v4A, hPos v4C v4B, hPos v4C v4C]
        rfl
      rw [hBits]; decide
    · have hBits : v4BitsFromTable ω = v4Q8TableNegBits := by
        dsimp [v4BitsFromTable]
        rw [hNeg v4A v4A, hNeg v4A v4B, hNeg v4A v4C,
            hNeg v4B v4A, hNeg v4B v4B, hNeg v4B v4C,
            hNeg v4C v4A, hNeg v4C v4B, hNeg v4C v4C]
        rfl
      rw [hBits]; decide

-- ============================================================================
-- 2. Universal Ceiling `dim_{𝔽_2} E ≤ 2` for Any `𝔽_2`-Bilinear Phase Law
-- ============================================================================

structure F2BilinearForm (V : Type) where
  zero : V
  add : V → V → V
  add_assoc : ∀ x y z : V, add (add x y) z = add x (add y z)
  add_comm : ∀ x y : V, add x y = add y x
  zero_add : ∀ x : V, add zero x = x
  add_self : ∀ x : V, add x x = zero
  ω : V → V → Bool
  bilin_left : ∀ x1 x2 y : V, ω (add x1 x2) y = xor (ω x1 y) (ω x2 y)
  bilin_right : ∀ x y1 y2 : V, ω x (add y1 y2) = xor (ω x y1) (ω x y2)

def f2Quad {V : Type} (F : F2BilinearForm V) (x : V) : Bool := F.ω x x

def f2Symp {V : Type} (F : F2BilinearForm V) (x y : V) : Bool := xor (F.ω x y) (F.ω y x)

def f2ExtMul {V : Type} (F : F2BilinearForm V) (u v : V × Bool) : V × Bool :=
  (F.add u.1 v.1, xor (xor u.2 v.2) (F.ω u.1 v.1))

theorem f2Bilinear_zero_left {V : Type} (F : F2BilinearForm V) (y : V) :
    F.ω F.zero y = false := by
  have h := F.bilin_left F.zero F.zero y
  rw [F.zero_add] at h
  revert h
  cases F.ω F.zero y <;> intro h <;> first | rfl | contradiction

theorem f2Bilinear_zero_right {V : Type} (F : F2BilinearForm V) (x : V) :
    F.ω x F.zero = false := by
  have h := F.bilin_right x F.zero F.zero
  rw [F.zero_add] at h
  revert h
  cases F.ω x F.zero <;> intro h <;> first | rfl | contradiction

theorem f2_polar_identity {V : Type} (F : F2BilinearForm V) (x y : V) :
    f2Quad F (F.add x y) = xor (xor (f2Quad F x) (f2Quad F y)) (f2Symp F x y) := by
  dsimp [f2Quad, f2Symp]
  rw [F.bilin_left x y (F.add x y), F.bilin_right x x y, F.bilin_right y x y]
  cases F.ω x x <;> cases F.ω x y <;> cases F.ω y x <;> cases F.ω y y <;> rfl

theorem f2_symp_bilinear_right {V : Type} (F : F2BilinearForm V) (x y z : V) :
    f2Symp F x (F.add y z) = xor (f2Symp F x y) (f2Symp F x z) := by
  dsimp [f2Symp]
  rw [F.bilin_right x y z, F.bilin_left y z x]
  cases F.ω x y <;> cases F.ω x z <;> cases F.ω y x <;> cases F.ω z x <;> rfl

theorem f2_central_extension_associative {V : Type} (F : F2BilinearForm V)
    (u v w : V × Bool) :
    f2ExtMul F (f2ExtMul F u v) w = f2ExtMul F u (f2ExtMul F v w) := by
  rcases u with ⟨x, su⟩; rcases v with ⟨y, sv⟩; rcases w with ⟨z, sw⟩
  apply Prod.ext
  · exact F.add_assoc x y z
  · dsimp [f2ExtMul]
    rw [F.bilin_left x y z, F.bilin_right x y z]
    cases su <;> cases sv <;> cases sw <;>
      cases F.ω x y <;> cases F.ω x z <;> cases F.ω y z <;> rfl

/-- Universal `dim_{𝔽_2} E ≤ 2` ceiling for **any** `𝔽_2`-bilinear phase law `ω`:
    no three elements `a, b, c ∈ V` can have `Q = true` on all `7` non-zero `𝔽_2`-combinations
    `{a, b, c, a ⊕ b, a ⊕ c, b ⊕ c, a ⊕ (b ⊕ c)}`. -/
theorem f2_bilinear_anisotropic_forbids_three_generators {V : Type} (F : F2BilinearForm V)
    (a b c : V)
    (ha : f2Quad F a = true)
    (hb : f2Quad F b = true)
    (hc : f2Quad F c = true)
    (hab : f2Quad F (F.add a b) = true)
    (hac : f2Quad F (F.add a c) = true)
    (hbc : f2Quad F (F.add b c) = true)
    (habc : f2Quad F (F.add a (F.add b c)) = true) :
    False := by
  have pAB := f2_polar_identity F a b
  rw [ha, hb, hab] at pAB
  have bAB : f2Symp F a b = true := by
    revert pAB; cases f2Symp F a b <;> intro h <;> first | rfl | contradiction
  have pAC := f2_polar_identity F a c
  rw [ha, hc, hac] at pAC
  have bAC : f2Symp F a c = true := by
    revert pAC; cases f2Symp F a c <;> intro h <;> first | rfl | contradiction
  have pA_BC := f2_polar_identity F a (F.add b c)
  rw [ha, hbc, habc, f2_symp_bilinear_right F a b c, bAB, bAC] at pA_BC
  contradiction

-- ============================================================================
-- 3. Directed Ring Law `ω_N`, Uniqueness of `N = 3`, and `S_16` Automaton
-- ============================================================================

def bvecAnd : {N : Nat} → BVec N → BVec N → BVec N
  | _, .nil, .nil => .nil
  | _, .cons x xs, .cons y ys => .cons (x && y) (bvecAnd xs ys)

def bvecPopcnt : {N : Nat} → BVec N → Nat
  | _, .nil => 0
  | _, .cons x xs => (if x then 1 else 0) + bvecPopcnt xs

def bvecSnoc : {N : Nat} → BVec N → Bool → BVec (N + 1)
  | _, .nil, a => .cons a .nil
  | _, .cons b bs, a => .cons b (bvecSnoc bs a)

def bvecInit : {N : Nat} → BVec (N + 1) → BVec N
  | 0, .cons _ .nil => .nil
  | _ + 1, .cons b bs => .cons b (bvecInit bs)

def bvecLast : {N : Nat} → BVec (N + 1) → Bool
  | 0, .cons b .nil => b
  | _ + 1, .cons _ bs => bvecLast bs

/-- Inverse shift `rot_N⁻¹`: `(y_0, y_1, ..., y_{N-1}) ↦ (y_1, ..., y_{N-1}, y_0)`. -/
def bvecRotLeft : {N : Nat} → BVec N → BVec N
  | _, .nil => .nil
  | _, .cons b bs => bvecSnoc bs b

/-- Forward shift `S = rot_N`: `(x_0, ..., x_{N-2}, x_{N-1}) ↦ (x_{N-1}, x_0, ..., x_{N-2})`. -/
def bvecRotRight : {N : Nat} → BVec N → BVec N
  | 0, .nil => .nil
  | _ + 1, x => .cons (bvecLast x) (bvecInit x)

def bvecRotRightIter {N : Nat} : Nat → BVec N → BVec N
  | 0, x => x
  | k + 1, x => bvecRotRight (bvecRotRightIter k x)

def bvecRotLeftIter {N : Nat} : Nat → BVec N → BVec N
  | 0, x => x
  | k + 1, x => bvecRotLeft (bvecRotLeftIter k x)

/-- Directed ring phase law `ω_N(x, y) = popcnt(x ∧ rot_N⁻¹(y)) mod 2`. -/
def ringOmega {N : Nat} (x y : BVec N) : Bool :=
  bvecOddPopcnt (bvecAnd x (bvecRotLeft y))

def ringSymp {N : Nat} (x y : BVec N) : Bool :=
  xor (ringOmega x y) (ringOmega y x)

def inEvenRingSubspace {N : Nat} (x : BVec N) : Bool :=
  !bvecOddPopcnt x

theorem bvecSnoc_init_last : ∀ {N : Nat} (x : BVec (N + 1)),
    bvecSnoc (bvecInit x) (bvecLast x) = x
  | 0, .cons b .nil => rfl
  | _ + 1, .cons b bs => by simp [bvecInit, bvecLast, bvecSnoc, bvecSnoc_init_last bs]

theorem bvecInit_snoc : ∀ {N : Nat} (xs : BVec N) (a : Bool),
    bvecInit (bvecSnoc xs a) = xs
  | 0, .nil, _ => rfl
  | _ + 1, .cons b bs, a => by simp [bvecSnoc, bvecInit, bvecInit_snoc bs a]

theorem bvecLast_snoc : ∀ {N : Nat} (xs : BVec N) (a : Bool),
    bvecLast (bvecSnoc xs a) = a
  | 0, .nil, _ => rfl
  | _ + 1, .cons _ bs, a => by simp [bvecSnoc, bvecLast, bvecLast_snoc bs a]

theorem bvecRotLeft_rotRight : ∀ {N : Nat} (x : BVec N),
    bvecRotLeft (bvecRotRight x) = x
  | 0, .nil => rfl
  | _ + 1, x => by simp [bvecRotRight, bvecRotLeft, bvecSnoc_init_last x]

theorem bvecRotRight_rotLeft : ∀ {N : Nat} (x : BVec N),
    bvecRotRight (bvecRotLeft x) = x
  | 0, .nil => rfl
  | _ + 1, .cons b bs => by simp [bvecRotLeft, bvecRotRight, bvecLast_snoc, bvecInit_snoc]

theorem bvecAnd_xor_left : ∀ {N : Nat} (x1 x2 y : BVec N),
    bvecAnd (bvecXor x1 x2) y = bvecXor (bvecAnd x1 y) (bvecAnd x2 y)
  | 0, .nil, .nil, .nil => rfl
  | _ + 1, .cons x1 xs1, .cons x2 xs2, .cons y ys => by
    simp only [bvecXor, bvecAnd, bvecAnd_xor_left xs1 xs2 ys]
    cases x1 <;> cases x2 <;> cases y <;> rfl

theorem bvecAnd_xor_right : ∀ {N : Nat} (x y1 y2 : BVec N),
    bvecAnd x (bvecXor y1 y2) = bvecXor (bvecAnd x y1) (bvecAnd x y2)
  | 0, .nil, .nil, .nil => rfl
  | _ + 1, .cons x xs, .cons y1 ys1, .cons y2 ys2 => by
    simp only [bvecXor, bvecAnd, bvecAnd_xor_right xs ys1 ys2]
    cases x <;> cases y1 <;> cases y2 <;> rfl

theorem bvecSnoc_xor : ∀ {N : Nat} (x y : BVec N) (a b : Bool),
    bvecSnoc (bvecXor x y) (xor a b) = bvecXor (bvecSnoc x a) (bvecSnoc y b)
  | 0, .nil, .nil, _, _ => rfl
  | _ + 1, .cons x xs, .cons y ys, a, b => by
    simp [bvecXor, bvecSnoc, bvecSnoc_xor xs ys a b]

theorem bvecRotLeft_xor : ∀ {N : Nat} (x y : BVec N),
    bvecRotLeft (bvecXor x y) = bvecXor (bvecRotLeft x) (bvecRotLeft y)
  | 0, .nil, .nil => rfl
  | _ + 1, .cons x xs, .cons y ys => by simp [bvecXor, bvecRotLeft, bvecSnoc_xor]

def ringBilinearForm (N : Nat) : F2BilinearForm (BVec N) where
  zero := bvecZero N
  add := bvecXor
  add_assoc := bvecXor_assoc
  add_comm := bvecXor_comm
  zero_add := bvecXor_zero_left
  add_self := bvecXor_self
  ω := ringOmega
  bilin_left x1 x2 y := by
    dsimp [ringOmega]
    rw [bvecAnd_xor_left, bvecOddPopcnt_xor]
  bilin_right x y1 y2 := by
    dsimp [ringOmega]
    rw [bvecRotLeft_xor, bvecAnd_xor_right, bvecOddPopcnt_xor]

/-- Universal bilinearity and central-extension associativity of `ω_N` for **every** `N ∈ ℕ`. -/
theorem ringOmega_bilinear_and_assoc (N : Nat) (u v w : BVec N × Bool) :
    (ringOmega (bvecXor u.1 v.1) w.1 = xor (ringOmega u.1 w.1) (ringOmega v.1 w.1)) ∧
    (ringOmega u.1 (bvecXor v.1 w.1) = xor (ringOmega u.1 v.1) (ringOmega u.1 w.1)) ∧
    f2ExtMul (ringBilinearForm N) (f2ExtMul (ringBilinearForm N) u v) w =
      f2ExtMul (ringBilinearForm N) u (f2ExtMul (ringBilinearForm N) v w) := by
  exact ⟨(ringBilinearForm N).bilin_left u.1 v.1 w.1,
         (ringBilinearForm N).bilin_right u.1 v.1 w.1,
         f2_central_extension_associative (ringBilinearForm N) u v w⟩

theorem bvecInit_and : ∀ {N : Nat} (x y : BVec (N + 1)),
    bvecInit (bvecAnd x y) = bvecAnd (bvecInit x) (bvecInit y)
  | 0, .cons _ .nil, .cons _ .nil => rfl
  | _ + 1, .cons x xs, .cons y ys => by simp [bvecAnd, bvecInit, bvecInit_and xs ys]

theorem bvecLast_and : ∀ {N : Nat} (x y : BVec (N + 1)),
    bvecLast (bvecAnd x y) = (bvecLast x && bvecLast y)
  | 0, .cons x .nil, .cons y .nil => rfl
  | _ + 1, .cons _ xs, .cons _ ys => by simp [bvecAnd, bvecLast, bvecLast_and xs ys]

theorem bvecInit_xor : ∀ {N : Nat} (x y : BVec (N + 1)),
    bvecInit (bvecXor x y) = bvecXor (bvecInit x) (bvecInit y)
  | 0, .cons _ .nil, .cons _ .nil => rfl
  | _ + 1, .cons x xs, .cons y ys => by simp [bvecXor, bvecInit, bvecInit_xor xs ys]

theorem bvecLast_xor : ∀ {N : Nat} (x y : BVec (N + 1)),
    bvecLast (bvecXor x y) = xor (bvecLast x) (bvecLast y)
  | 0, .cons x .nil, .cons y .nil => rfl
  | _ + 1, .cons _ xs, .cons _ ys => by simp [bvecXor, bvecLast, bvecLast_xor xs ys]

theorem bvecRotRight_and : ∀ {N : Nat} (x y : BVec N),
    bvecRotRight (bvecAnd x y) = bvecAnd (bvecRotRight x) (bvecRotRight y)
  | 0, .nil, .nil => rfl
  | _ + 1, x, y => by simp [bvecRotRight, bvecAnd, bvecLast_and, bvecInit_and]

theorem bvecRotRight_xor : ∀ {N : Nat} (x y : BVec N),
    bvecRotRight (bvecXor x y) = bvecXor (bvecRotRight x) (bvecRotRight y)
  | 0, .nil, .nil => rfl
  | _ + 1, x, y => by simp [bvecRotRight, bvecXor, bvecLast_xor, bvecInit_xor]

theorem bvecPopcnt_snoc : ∀ {N : Nat} (xs : BVec N) (a : Bool),
    bvecPopcnt (bvecSnoc xs a) = bvecPopcnt xs + (if a then 1 else 0)
  | 0, .nil, a => by simp [bvecSnoc, bvecPopcnt]
  | _ + 1, .cons b bs, a => by simp only [bvecSnoc, bvecPopcnt, bvecPopcnt_snoc bs a]; omega

theorem bvecOddPopcnt_snoc : ∀ {N : Nat} (xs : BVec N) (a : Bool),
    bvecOddPopcnt (bvecSnoc xs a) = xor (bvecOddPopcnt xs) a
  | 0, .nil, a => by cases a <;> rfl
  | _ + 1, .cons b bs, a => by
    simp only [bvecSnoc, bvecOddPopcnt, bvecOddPopcnt_snoc bs a]
    cases b <;> cases bvecOddPopcnt bs <;> cases a <;> rfl

theorem bvecPopcnt_rotLeft : ∀ {N : Nat} (x : BVec N),
    bvecPopcnt (bvecRotLeft x) = bvecPopcnt x
  | 0, .nil => rfl
  | _ + 1, .cons b bs => by simp only [bvecRotLeft, bvecPopcnt, bvecPopcnt_snoc]; omega

theorem bvecOddPopcnt_rotLeft : ∀ {N : Nat} (x : BVec N),
    bvecOddPopcnt (bvecRotLeft x) = bvecOddPopcnt x
  | 0, .nil => rfl
  | _ + 1, .cons b bs => by
    simp only [bvecRotLeft, bvecOddPopcnt, bvecOddPopcnt_snoc]
    cases b <;> cases bvecOddPopcnt bs <;> rfl

theorem bvecPopcnt_rotRight {N : Nat} (x : BVec N) :
    bvecPopcnt (bvecRotRight x) = bvecPopcnt x := by
  rw [← bvecPopcnt_rotLeft (bvecRotRight x), bvecRotLeft_rotRight]

theorem bvecOddPopcnt_rotRight {N : Nat} (x : BVec N) :
    bvecOddPopcnt (bvecRotRight x) = bvecOddPopcnt x := by
  rw [← bvecOddPopcnt_rotLeft (bvecRotRight x), bvecRotLeft_rotRight]

def bvecHamming {N : Nat} (x y : BVec N) : Nat :=
  bvecPopcnt (bvecXor x y)

/-- Universal shift invariance of `E_N`, `ω_N(S x, S y) = ω_N(x, y)`, and squared Hamming distance
    `d²(S x, S y) = d²(x, y)` for **every** `N ∈ ℕ`. -/
theorem ringOmega_and_hamming_shift_invariant {N : Nat} (x y : BVec N) :
    inEvenRingSubspace (bvecRotRight x) = inEvenRingSubspace x ∧
    ringOmega (bvecRotRight x) (bvecRotRight y) = ringOmega x y ∧
    bvecHamming (bvecRotRight x) (bvecRotRight y) = bvecHamming x y := by
  refine ⟨by simp [inEvenRingSubspace, bvecOddPopcnt_rotRight], ?_, ?_⟩
  · dsimp [ringOmega]
    rw [bvecRotLeft_rotRight]
    conv => lhs; arg 1; arg 2; rw [← bvecRotRight_rotLeft y]
    rw [← bvecRotRight_and, bvecOddPopcnt_rotRight]
  · dsimp [bvecHamming]
    rw [← bvecRotRight_xor, bvecPopcnt_rotRight]

theorem ringOmega_rotLeft_invariant {N : Nat} (x y : BVec N) :
    ringOmega (bvecRotLeft x) (bvecRotLeft y) = ringOmega x y := by
  have h := (ringOmega_and_hamming_shift_invariant (bvecRotLeft x) (bvecRotLeft y)).2.1
  rw [bvecRotRight_rotLeft, bvecRotRight_rotLeft] at h
  exact h.symm

/-- `N = 2` degeneracy (`ω_2 = false` on all of `E_2`) and `N = 4` **complete commutativity**
    (`B_4(x, y) = false` on all `8 × 8 = 64` pairs of `E_4 × E_4`, hence zero `Q_8` subgroups). -/
theorem ring_n2_degenerate_and_n4_commutative :
    (let e2 := (allBVec 2).filter inEvenRingSubspace
     (e2.length == 2) && (e2.all fun x => e2.all fun y => ringOmega x y == false)) &&
    (let e4 := (allBVec 4).filter inEvenRingSubspace
     (e4.length == 8) && (e4.all fun x => e4.all fun y => ringSymp x y == false)) = true := by
  decide

def ring3A : BVec 3 := .cons false (.cons true (.cons true .nil))  -- 011
def ring3B : BVec 3 := .cons true (.cons true (.cons false .nil))  -- 110
def ring3C : BVec 3 := .cons true (.cons false (.cons true .nil))  -- 101

/-- Canonical `Q_8` on `N = 3` (`E_3 = {000, 011, 110, 101}`):
    every non-zero `x ∈ E_3` satisfies `ω_3(x, x) = true`, distinct non-zero elements anticommute,
    `bvecRotLeft` has order `3` (`011 ↦ 110 ↦ 101 ↦ 011`), and in the dyadic superposition algebra
    `-W_3 = -(1 + A + B + AB) / 2` has exact order `3` (`(-2 W_3)^3 = +8 · 1`) while realizing the
    cyclic 3-axis shift `A ↦ B ↦ AB ↦ A` by inner conjugation. -/
theorem ring_n3_universal_double_return_and_hurwitz_automorphism :
    (let e3 := (allBVec 3).filter inEvenRingSubspace
     (e3.length == 4) &&
     (e3.all fun x => if x == bvecZero 3 then true else ringOmega x x) &&
     (ringSymp ring3A ring3B && ringSymp ring3B ring3C && ringSymp ring3C ring3A) &&
     (bvecRotLeft ring3A == ring3B) &&
     (bvecRotLeft ring3B == ring3C) &&
     (bvecRotLeft ring3C == ring3A)) &&
    (let negTwoW3 := cl4Scale (-1) twoW3
     let negTwoW3Inv := cl4Scale (-1) twoW3Inv
     (cl4Mul (cl4Mul negTwoW3 negTwoW3) negTwoW3 == cl4Scale 8 cl4One) &&
     (cl4Mul (cl4Mul negTwoW3 genA) negTwoW3Inv == cl4Scale 4 genB) &&
     (cl4Mul (cl4Mul negTwoW3 genB) negTwoW3Inv == cl4Scale 4 genAB) &&
     (cl4Mul (cl4Mul negTwoW3 genAB) negTwoW3Inv == cl4Scale 4 genA)) = true := by
  decide

/-- Even-pair coordinate map `(a, b) ↦ (a, a ⊕ b, b) ∈ E_3` (`(true,false) ↦ 110 = ring3B`,
    `(false,true) ↦ 011 = ring3A`, `(true,true) ↦ 101 = ring3C`) and its inverse on `E_3`. -/
def evenPair (a b : Bool) : BVec 3 :=
  .cons a (.cons (xor a b) (.cons b .nil))

def evenPairInv (v : BVec 3) : Bool × Bool :=
  match v with
  | .cons a (.cons _ (.cons b .nil)) => (a, b)

def q8Inv (u : Q8) : Q8 :=
  let (s, a, b) := u
  if !a && !b then (s, false, false) else (!s, a, b)

def q8ToCl4 (g : Q8) : Cl4 :=
  let (s, a, b) := g
  let sign : Int := if s then -1 else 1
  let base : Cl4 :=
    match a, b with
    | false, false => cl4One
    | true, false  => genA
    | false, true  => genB
    | true, true   => genAB
  cl4Scale sign base

def ring3SignedToCl4 (s : Bool) (v : BVec 3) : Cl4 :=
  let (a, b) := evenPairInv v
  q8ToCl4 (s, a, b)

/-- Signed intertwining between `bvecRotRight` on `Bool × E_3` and Hurwitz `-W_3` conjugation:
    1. Under `evenPair`, `bvecRotRight` sends `110 ↦ 011 ↦ 101 ↦ 110` (`i ↦ j ↦ k ↦ i`), and for
       **all `8` signed elements `(s, v)` of `Bool × E_3`**, conjugation by `-W_3` in the dyadic
       Hurwitz algebra matches `(s, v) ↦ (s, bvecRotRight v)` sign-for-sign;
    2. Inside the finite 8-element group `Q_8` itself, every inner conjugation `x ↦ u x u⁻¹` has
       order dividing `2` (`Ad_u² = id`), proving that the order-3 shift `bvecRotRight` is outer on
       discrete `Q_8` and becomes inner only via superposition (`-W_3`). -/
theorem ring_n3_hurwitz_signed_intertwining_and_outer_on_q8 :
    (let e3 := (allBVec 3).filter inEvenRingSubspace
     let negTwoW3 := cl4Scale (-1) twoW3
     let negTwoW3Inv := cl4Scale (-1) twoW3Inv
     (bvecRotRight ring3B == ring3A) &&
     (bvecRotRight ring3A == ring3C) &&
     (bvecRotRight ring3C == ring3B) &&
     ([false, true].all fun s => e3.all fun v =>
       cl4Mul (cl4Mul negTwoW3 (ring3SignedToCl4 s v)) negTwoW3Inv ==
         cl4Scale 4 (ring3SignedToCl4 s (bvecRotRight v))) &&
     (allQ8.all fun u => allQ8.all fun x =>
       q8Mul (q8Mul u (q8Mul (q8Mul u x) (q8Inv u))) (q8Inv u) == x)) = true := by
  decide

theorem bvecAnd_zero_left : ∀ {N : Nat} (y : BVec N),
    bvecAnd (bvecZero N) y = bvecZero N
  | 0, .nil => rfl
  | _ + 1, .cons _ ys => by simp [bvecZero, bvecAnd, bvecAnd_zero_left ys]

theorem bvecAnd_cons_false_zero_left {N : Nat} (y : BVec (N + 1)) :
    bvecAnd (.cons false (bvecZero N)) y = .cons false (bvecZero N) :=
  bvecAnd_zero_left y

theorem bvecSnoc_zero_succ (m : Nat) (a : Bool) :
    bvecSnoc (bvecZero (m + 1)) a = .cons false (bvecSnoc (bvecZero m) a) := rfl

theorem bvecAnd_snoc : ∀ {N : Nat} (x y : BVec N) (a b : Bool),
    bvecAnd (bvecSnoc x a) (bvecSnoc y b) = bvecSnoc (bvecAnd x y) (a && b)
  | 0, .nil, .nil, _, _ => rfl
  | _ + 1, .cons x xs, .cons y ys, a, b => by
    simp [bvecSnoc, bvecAnd, bvecAnd_snoc xs ys a b]

/-- Non-adjacent witness `e_0 ⊕ e_2 ∈ E_{m+4}` for **every** ring length `N = m + 4 ≥ 4`:
    `x ∧ rot_N⁻¹(x) = 0`, so `ω_N(x, x) = false` (`X^2 = +1`, breaking universal double return). -/
def ringWitnessE0E2 (m : Nat) : BVec (m + 4) :=
  .cons true (.cons false (.cons true (.cons false (bvecZero m))))

theorem ring_n_ge_4_breaks_universal_double_return (m : Nat) :
    let x := ringWitnessE0E2 m
    x ≠ bvecZero (m + 4) ∧
    inEvenRingSubspace x = true ∧
    bvecAnd x (bvecRotLeft x) = bvecZero (m + 4) ∧
    ringOmega x x = false := by
  have hand : bvecAnd (ringWitnessE0E2 m) (bvecRotLeft (ringWitnessE0E2 m)) = bvecZero (m + 4) := by
    simp only [ringWitnessE0E2, bvecRotLeft, bvecSnoc, bvecAnd,
               Bool.true_and, Bool.false_and, bvecAnd_cons_false_zero_left]
    rfl
  refine ⟨?_, ?_, hand, ?_⟩
  · intro h
    have h0 : (match ringWitnessE0E2 m with | .cons b _ => b) =
              (match bvecZero (m + 4) with | .cons b _ => b) :=
      congrArg (fun v => match v with | .cons b _ => b) h
    simp [ringWitnessE0E2, bvecZero] at h0
  · simp [ringWitnessE0E2, inEvenRingSubspace, bvecOddPopcnt, bvecOddPopcnt_zero]
  · dsimp [ringOmega]; rw [hand, bvecOddPopcnt_zero]

/- Collision-History Automaton on `Ω = BVec 3 × Bool` (`|Ω| = 16` unsigned states) in `Sym(Ω)`. -/
abbrev Ring3State := BVec 3 × Bool

def ring3Trans (x : BVec 3) (st : Ring3State) : Ring3State :=
  (bvecXor st.1 x, xor st.2 (ringOmega x st.1))

def ring3FlipTrigger (st : Ring3State) : Ring3State :=
  (st.1, !st.2)

/-- Exact composition law `(T_x ∘ T_y)(q, s) = (q ⊕ (x ⊕ y), s ⊕ ω_3(x ⊕ y, q) ⊕ ω_3(x, y))`
    showing how mutating occupancy `q ↦ q ⊕ y` generates the cocycle phase `ω_3(x, y)` without
    any manual sign table. -/
theorem ring3Trans_comp_law (x y : BVec 3) (st : Ring3State) :
    ring3Trans x (ring3Trans y st) =
      (bvecXor st.1 (bvecXor x y),
       xor (xor st.2 (ringOmega (bvecXor x y) st.1)) (ringOmega x y)) := by
  rcases st with ⟨q, s⟩
  dsimp [ring3Trans]
  have hbL := (ringBilinearForm 3).bilin_left x y q
  have hbR := (ringBilinearForm 3).bilin_right x q y
  apply Prod.ext
  · rw [bvecXor_assoc, bvecXor_comm y x]
  · dsimp [ringBilinearForm] at hbL hbR
    rw [hbR, hbL]
    cases s <;> cases ringOmega x q <;> cases ringOmega y q <;> cases ringOmega x y <;> rfl

def allRing3States : List Ring3State :=
  (allBVec 3).flatMap fun q => [(q, false), (q, true)]

theorem mem_allBVec : ∀ {N : Nat} (x : BVec N), x ∈ allBVec N
  | 0, .nil => by simp [allBVec]
  | N + 1, .cons b bs => by
    simp only [allBVec, List.mem_flatMap]
    refine ⟨bs, mem_allBVec bs, ?_⟩
    cases b <;> simp

theorem mem_allRing3States (st : Ring3State) : st ∈ allRing3States := by
  rcases st with ⟨q, s⟩
  simp only [allRing3States, List.mem_flatMap]
  refine ⟨q, mem_allBVec q, ?_⟩
  cases s <;> simp

def q8ToRing3Aut (g : Q8) : Ring3State → Ring3State :=
  let (s, a, b) := g
  let mask := bvecXor (if a then ring3A else bvecZero 3) (if b then ring3B else bvecZero 3)
  let base := ring3Trans mask
  -- Note `ringOmega ring3A ring3B = true` while `q8Mul (false,true,false) (false,false,true) = (false,true,true)`,
  -- so `(false, true, true)` maps to `T_A ∘ T_B = flipTrigger ∘ T_C`:
  let corr := a && b
  if xor s corr then fun st => ring3FlipTrigger (base st) else base

/-- In `Sym(Ω)` (`|Ω| = 16`), each `T_x` is an explicit bijection (injective + surjective) on `Ω`,
    and `{T_011, T_110}` generate an exact `8`-element subgroup closed under `id` and composition
    with both generators, isomorphic to `Q_8`. -/
theorem ring3_automaton_generates_exact_q8_in_sym16 :
    ((allRing3States.length == 16) &&
     -- 1. Injectivity and surjectivity of every `T_x` (`x ∈ BVec 3`) on the 16 states:
     ((allBVec 3).all fun x =>
       (allRing3States.all fun s1 => allRing3States.all fun s2 =>
         (ring3Trans x s1 == ring3Trans x s2) == (s1 == s2)) &&
       (allRing3States.all fun y =>
         allRing3States.any fun z => ring3Trans x z == y)) &&
     -- 2. Generators: `1 = id`, `i = T_011`, `j = T_110`, `i ∘ j = q8ToRing3Aut (false, true, true)`:
     (allRing3States.all fun st =>
       (q8ToRing3Aut (false, false, false) st == st) &&
       (q8ToRing3Aut (false, true, false) st == ring3Trans ring3A st) &&
       (q8ToRing3Aut (false, false, true) st == ring3Trans ring3B st) &&
       (ring3Trans ring3A (ring3Trans ring3A st) == ring3FlipTrigger st) &&
       (ring3Trans ring3B (ring3Trans ring3B st) == ring3FlipTrigger st) &&
       (ring3Trans ring3A (ring3Trans ring3B st) ==
         ring3FlipTrigger (ring3Trans ring3B (ring3Trans ring3A st)))) &&
     -- 3. Exact closure of the 8-element image under left/right composition with `T_011` and `T_110`:
     (allQ8.all fun g =>
       ([ring3A, ring3B].all fun gen =>
         (allQ8.any fun h => allRing3States.all fun st =>
           ring3Trans gen (q8ToRing3Aut g st) == q8ToRing3Aut h st) &&
         (allQ8.any fun h => allRing3States.all fun st =>
           q8ToRing3Aut g (ring3Trans gen st) == q8ToRing3Aut h st))) &&
     -- 4. Exact `Q_8` group homomorphism & injectivity in `Sym(Ω)` across all `8 × 8` pairs:
     (allQ8.all fun g1 => allQ8.all fun g2 =>
       allRing3States.all fun st =>
         q8ToRing3Aut (q8Mul g1 g2) st == q8ToRing3Aut g1 (q8ToRing3Aut g2 st)) &&
     (allQ8.all fun g1 => allQ8.all fun g2 =>
       (allRing3States.all fun st => q8ToRing3Aut g1 st == q8ToRing3Aut g2 st) == (g1 == g2))) = true := by
  decide

/-- Contrast theorem: any homomorphic parity character `sgn : G → Bool` (`sgn(g · h) = sgn(g) ⊕ sgn(h)`,
    such as classical permutation parity on fixed permutations) satisfies `sgn(g · h) = sgn(h · g)`
    and therefore can **never** distinguish `A · B` from `B · A`. -/
theorem homomorphic_parity_sign_always_symmetric {G : Type} (mul : G → G → G)
    (sgn : G → Bool) (hHom : ∀ x y : G, sgn (mul x y) = xor (sgn x) (sgn y)) (a b : G) :
    sgn (mul a b) = sgn (mul b a) := by
  rw [hHom a b, hHom b a]
  cases sgn a <;> cases sgn b <;> rfl

-- ============================================================================
-- 4. Minimal Translatable 3D Ring Packets (`∀ N ≥ 7`) and Exact Minimality
-- ============================================================================

def bvecCount01 : {N : Nat} → BVec N → BVec N → Int
  | 0, .nil, .nil => 0
  | _ + 1, .cons x xs, .cons y ys => (if (!x && y) then 1 else 0) + bvecCount01 xs ys

def bvecCount10 : {N : Nat} → BVec N → BVec N → Int
  | 0, .nil, .nil => 0
  | _ + 1, .cons x xs, .cons y ys => (if (x && !y) then 1 else 0) + bvecCount10 xs ys

def bvecCount11 : {N : Nat} → BVec N → BVec N → Int
  | 0, .nil, .nil => 0
  | _ + 1, .cons x xs, .cons y ys => (if (x && y) then 1 else 0) + bvecCount11 xs ys

def bvecCM4 {N : Nat} (u v : BVec N) : Int :=
  let z := bvecZero N
  let w := bvecXor u v
  cayleyMenger4
    (bvecHamming z u : Int) (bvecHamming z v : Int) (bvecHamming z w : Int)
    (bvecHamming u v : Int) (bvecHamming u w : Int) (bvecHamming v w : Int)

theorem bvec_hamming_distances_abc : ∀ {N : Nat} (u v : BVec N),
    let z := bvecZero N
    let w := bvecXor u v
    let a := bvecCount01 u v
    let b := bvecCount10 u v
    let c := bvecCount11 u v
    (bvecHamming z u : Int) = b + c ∧
    (bvecHamming z v : Int) = a + c ∧
    (bvecHamming z w : Int) = a + b ∧
    (bvecHamming u v : Int) = a + b ∧
    (bvecHamming u w : Int) = a + c ∧
    (bvecHamming v w : Int) = b + c
  | 0, .nil, .nil => by simp [bvecZero, bvecXor, bvecCount01, bvecCount10, bvecCount11, bvecHamming, bvecPopcnt]
  | _ + 1, .cons x xs, .cons y ys => by
    rcases bvec_hamming_distances_abc xs ys with ⟨h1, h2, h3, h4, h5, h6⟩
    dsimp only at *
    simp only [bvecZero, bvecXor, bvecCount01, bvecCount10, bvecCount11, bvecHamming, bvecPopcnt] at *
    cases x <;> cases y <;> dsimp at * <;> omega

theorem bvecCM4_eq_32_abc {N : Nat} (u v : BVec N) :
    bvecCM4 u v = 32 * bvecCount01 u v * bvecCount10 u v * bvecCount11 u v := by
  rcases bvec_hamming_distances_abc u v with ⟨h1, h2, h3, h4, h5, h6⟩
  dsimp [bvecCM4]
  rw [h1, h2, h3, h4, h5, h6]
  exact xor_cayley_menger_eq_32_abc (bvecCount01 u v) (bvecCount10 u v) (bvecCount11 u v)

theorem bvecCounts_snoc : ∀ {N : Nat} (x y : BVec N) (a b : Bool),
    bvecCount01 (bvecSnoc x a) (bvecSnoc y b) = bvecCount01 x y + (if (!a && b) then 1 else 0) ∧
    bvecCount10 (bvecSnoc x a) (bvecSnoc y b) = bvecCount10 x y + (if (a && !b) then 1 else 0) ∧
    bvecCount11 (bvecSnoc x a) (bvecSnoc y b) = bvecCount11 x y + (if (a && b) then 1 else 0)
  | 0, .nil, .nil, a, b => by simp [bvecSnoc, bvecCount01, bvecCount10, bvecCount11]
  | _ + 1, .cons x xs, .cons y ys, a, b => by
    rcases bvecCounts_snoc xs ys a b with ⟨c01, c10, c11⟩
    simp only [bvecSnoc, bvecCount01, bvecCount10, bvecCount11, c01, c10, c11]
    exact ⟨by omega, by omega, by omega⟩

theorem bvecCounts_rotLeft : ∀ {N : Nat} (x y : BVec N),
    bvecCount01 (bvecRotLeft x) (bvecRotLeft y) = bvecCount01 x y ∧
    bvecCount10 (bvecRotLeft x) (bvecRotLeft y) = bvecCount10 x y ∧
    bvecCount11 (bvecRotLeft x) (bvecRotLeft y) = bvecCount11 x y
  | 0, .nil, .nil => ⟨rfl, rfl, rfl⟩
  | _ + 1, .cons x xs, .cons y ys => by
    rcases bvecCounts_snoc xs ys x y with ⟨c01, c10, c11⟩
    simp only [bvecRotLeft, bvecCount01, bvecCount10, bvecCount11, c01, c10, c11]
    exact ⟨by omega, by omega, by omega⟩

theorem bvecCounts_rotRight {N : Nat} (x y : BVec N) :
    bvecCount01 (bvecRotRight x) (bvecRotRight y) = bvecCount01 x y ∧
    bvecCount10 (bvecRotRight x) (bvecRotRight y) = bvecCount10 x y ∧
    bvecCount11 (bvecRotRight x) (bvecRotRight y) = bvecCount11 x y := by
  have h := bvecCounts_rotLeft (bvecRotRight x) (bvecRotRight y)
  rw [bvecRotLeft_rotRight, bvecRotLeft_rotRight] at h
  exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

def generatesRingQ8 {N : Nat} (u v : BVec N) : Bool :=
  inEvenRingSubspace u &&
  inEvenRingSubspace v &&
  ringOmega u u &&
  ringOmega v v &&
  ringOmega (bvecXor u v) (bvecXor u v) &&
  ringSymp u v

theorem generatesRingQ8_rotRight {N : Nat} (u v : BVec N) :
    generatesRingQ8 (bvecRotRight u) (bvecRotRight v) = generatesRingQ8 u v := by
  rcases ringOmega_and_hamming_shift_invariant u u with ⟨heu, huu, _⟩
  rcases ringOmega_and_hamming_shift_invariant v v with ⟨hev, hvv, _⟩
  rcases ringOmega_and_hamming_shift_invariant u v with ⟨_, huv, _⟩
  rcases ringOmega_and_hamming_shift_invariant v u with ⟨_, hvu, _⟩
  rcases ringOmega_and_hamming_shift_invariant (bvecXor u v) (bvecXor u v) with ⟨_, hww, _⟩
  dsimp [generatesRingQ8, ringSymp]
  rw [heu, hev, huu, hvv, huv, hvu, ← bvecRotRight_xor, hww]

/-- By the `𝔽_2` polar identity, `ringOmega (u ⊕ v) (u ⊕ v) = true` follows automatically from
    `ringOmega u u = true`, `ringOmega v v = true`, and `ringSymp u v = true`. -/
theorem generatesRingQ8_sum_diag_redundant {N : Nat} (u v : BVec N)
    (huu : ringOmega u u = true) (hvv : ringOmega v v = true) (hsymp : ringSymp u v = true) :
    ringOmega (bvecXor u v) (bvecXor u v) = true := by
  have hp := f2_polar_identity (ringBilinearForm N) u v
  dsimp [f2Quad, f2Symp, ringBilinearForm] at hp
  rw [huu, hvv] at hp
  dsimp [ringSymp] at hsymp
  rw [hsymp] at hp
  exact hp

/-- Canonical embedding of `Q_8` into the central extension `E_N × Bool` generated by `(u, false)`
    and `(v, false)` for arbitrary `N : Nat`. -/
def ringQ8Embed {N : Nat} (u v : BVec N) (g : Q8) : BVec N × Bool :=
  let (s, a, b) := g
  let vec := bvecXor (if a then u else bvecZero N) (if b then v else bvecZero N)
  let corr := (a && b) && ringOmega u v
  (vec, xor s corr)

theorem bvecXor_four {N : Nat} (p q r s : BVec N) :
    bvecXor (bvecXor p q) (bvecXor r s) = bvecXor (bvecXor p r) (bvecXor q s) := by
  rw [bvecXor_assoc, ← bvecXor_assoc q r s, bvecXor_comm q r, bvecXor_assoc r q s, ← bvecXor_assoc]

theorem bvecXor_ite_same {N : Nat} (u : BVec N) (a c : Bool) :
    bvecXor (if a then u else bvecZero N) (if c then u else bvecZero N) =
      if xor a c then u else bvecZero N := by
  cases a <;> cases c <;> simp [bvecXor_zero_left, bvecXor_zero_right, bvecXor_self]

theorem ringOmega_linComb {N : Nat} (u v : BVec N) (a b c d : Bool) :
    ringOmega (bvecXor (if a then u else bvecZero N) (if b then v else bvecZero N))
              (bvecXor (if c then u else bvecZero N) (if d then v else bvecZero N)) =
      xor (xor (a && c && ringOmega u u) (a && d && ringOmega u v))
          (xor (b && c && ringOmega v u) (b && d && ringOmega v v)) := by
  have zL := f2Bilinear_zero_left (ringBilinearForm N)
  have zR := f2Bilinear_zero_right (ringBilinearForm N)
  have bL := (ringBilinearForm N).bilin_left
  have bR := (ringBilinearForm N).bilin_right
  dsimp [ringBilinearForm] at zL zR bL bR
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [bvecXor_zero_left, bvecXor_zero_right, zL, zR, bL, bR] <;>
    cases ringOmega u u <;> cases ringOmega u v <;> cases ringOmega v u <;> cases ringOmega v v <;> rfl

/-- Universal `Q_8` subgroup theorem for **arbitrary** `N : Nat` and `u, v : BVec N`:
    whenever `generatesRingQ8 u v = true`, `ringQ8Embed u v : Q8 → BVec N × Bool` lands in
    `E_N × Bool`, sends `i ↦ (u, false)` and `j ↦ (v, false)`, is a group homomorphism from `q8Mul`
    to `f2ExtMul (ringBilinearForm N)`, and is strictly injective (`8` distinct elements). -/
theorem generatesRingQ8_subgroup_isomorphism {N : Nat} (u v : BVec N)
    (hq8 : generatesRingQ8 u v = true) :
    (∀ g : Q8, inEvenRingSubspace (ringQ8Embed u v g).1 = true) ∧
    ringQ8Embed u v (false, false, false) = (bvecZero N, false) ∧
    ringQ8Embed u v (true, false, false) = (bvecZero N, true) ∧
    ringQ8Embed u v (false, true, false) = (u, false) ∧
    ringQ8Embed u v (false, false, true) = (v, false) ∧
    (∀ g1 g2 : Q8,
      f2ExtMul (ringBilinearForm N) (ringQ8Embed u v g1) (ringQ8Embed u v g2) =
        ringQ8Embed u v (q8Mul g1 g2)) ∧
    (∀ g1 g2 : Q8, ringQ8Embed u v g1 = ringQ8Embed u v g2 ↔ g1 = g2) := by
  dsimp [generatesRingQ8, ringSymp] at hq8
  have hu_ev : inEvenRingSubspace u = true := by
    revert hq8; cases inEvenRingSubspace u <;> simp
  have hv_ev : inEvenRingSubspace v = true := by
    revert hq8; cases inEvenRingSubspace u <;> cases inEvenRingSubspace v <;> simp
  have huu : ringOmega u u = true := by
    revert hq8
    cases inEvenRingSubspace u <;> cases inEvenRingSubspace v <;> cases ringOmega u u <;> simp
  have hvv : ringOmega v v = true := by
    revert hq8
    cases inEvenRingSubspace u <;> cases inEvenRingSubspace v <;>
      cases ringOmega u u <;> cases ringOmega v v <;> simp
  have hsymp : xor (ringOmega u v) (ringOmega v u) = true := by
    revert hq8
    cases inEvenRingSubspace u <;> cases inEvenRingSubspace v <;>
      cases ringOmega u u <;> cases ringOmega v v <;>
      cases ringOmega (bvecXor u v) (bvecXor u v) <;>
      cases xor (ringOmega u v) (ringOmega v u) <;> simp
  have hz0 : ringOmega (bvecZero N) (bvecZero N) = false :=
    f2Bilinear_zero_left (ringBilinearForm N) (bvecZero N)
  have hu_nz : u ≠ bvecZero N := by
    intro h0; rw [h0, hz0] at huu; contradiction
  have hv_nz : v ≠ bvecZero N := by
    intro h0; rw [h0, hz0] at hvv; contradiction
  have huv_ne : u ≠ v := by
    intro heq; subst heq; simp at hsymp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨s, a, b⟩
    dsimp [ringQ8Embed, inEvenRingSubspace] at hu_ev hv_ev ⊢
    have hu_f : bvecOddPopcnt u = false := by revert hu_ev; cases bvecOddPopcnt u <;> simp
    have hv_f : bvecOddPopcnt v = false := by revert hv_ev; cases bvecOddPopcnt v <;> simp
    cases a <;> cases b <;>
      simp [bvecXor_zero_left, bvecXor_zero_right, bvecOddPopcnt_zero, bvecOddPopcnt_xor, hu_f, hv_f]
  · dsimp [ringQ8Embed]; rw [bvecXor_zero_left]; rfl
  · dsimp [ringQ8Embed]; rw [bvecXor_zero_left]; rfl
  · dsimp [ringQ8Embed]; rw [bvecXor_zero_right]; rfl
  · dsimp [ringQ8Embed]; rw [bvecXor_zero_left]; rfl
  · intro ⟨s, a, b⟩ ⟨t, c, d⟩
    apply Prod.ext
    · dsimp [f2ExtMul, ringBilinearForm, ringQ8Embed, q8Mul]
      rw [bvecXor_four, bvecXor_ite_same, bvecXor_ite_same]; rfl
    · dsimp [f2ExtMul, ringBilinearForm, ringQ8Embed, q8Mul]
      rw [ringOmega_linComb u v a b c d, huu, hvv]
      revert hsymp
      cases ringOmega u v <;> cases ringOmega v u <;> intro hsymp
      · contradiction
      · cases s <;> cases t <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl
      · cases s <;> cases t <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl
      · contradiction
  · intro ⟨s1, a1, b1⟩ ⟨s2, a2, b2⟩
    constructor
    · intro hEq
      have hVec : bvecXor (if a1 then u else bvecZero N) (if b1 then v else bvecZero N) =
                  bvecXor (if a2 then u else bvecZero N) (if b2 then v else bvecZero N) :=
        congrArg Prod.fst hEq
      have hDiff :
          bvecXor (if xor a1 a2 then u else bvecZero N) (if xor b1 b2 then v else bvecZero N) =
            bvecZero N := by
        have hx := congrArg (fun z =>
          bvecXor z (bvecXor (if a2 then u else bvecZero N) (if b2 then v else bvecZero N))) hVec
        rw [bvecXor_self] at hx
        rw [bvecXor_four, bvecXor_ite_same, bvecXor_ite_same] at hx
        exact hx
      have hab : a1 = a2 ∧ b1 = b2 := by
        generalize hda : xor a1 a2 = da at hDiff
        generalize hdb : xor b1 b2 = db at hDiff
        cases da <;> cases db
        · constructor
          · revert hda; cases a1 <;> cases a2 <;> simp
          · revert hdb; cases b1 <;> cases b2 <;> simp
        · simp [bvecXor_zero_left] at hDiff; exact False.elim (hv_nz hDiff)
        · simp [bvecXor_zero_right] at hDiff; exact False.elim (hu_nz hDiff)
        · exfalso
          have huv0 : bvecXor u v = bvecZero N := hDiff
          have heq : u = v := by
            have h1 := congrArg (fun z => bvecXor z v) huv0
            rw [bvecXor_assoc, bvecXor_self, bvecXor_zero_right, bvecXor_zero_left] at h1
            exact h1
          exact huv_ne heq
      rcases hab with ⟨rfl, rfl⟩
      have hSign : xor s1 ((a1 && b1) && ringOmega u v) = xor s2 ((a1 && b1) && ringOmega u v) :=
        congrArg Prod.snd hEq
      have hs : s1 = s2 := by
        revert hSign; cases s1 <;> cases s2 <;> cases ((a1 && b1) && ringOmega u v) <;> simp
      rw [hs]
    · intro h; rw [h]

/-- Separation of algebraic `Q_8` from geometric 3D volume:
    1. For **every** `N = m + 5 ≥ 5`, `A = {0, 1}` and `B = {2, 3}` generate `Q_8` under `ω_N`,
       yet `c = 0 ⇒ CM_4 = 0` (`V² = 0`).
    2. On `N = 5` (`A = {0, 1}`, `B = {0, 2, 3, 4}`) and `N = 6` (`001111`, `110011`), pairs in `E_N`
       generate `Q_8` with `(a, b, c) = (3, 1, 1)` (`CM_4 = 96`) and `(2, 2, 2)` (`CM_4 = 256`). -/
def coplanarQ8PairA (m : Nat) : BVec (m + 5) :=
  .cons true (.cons true (.cons false (.cons false (.cons false (bvecZero m)))))

def coplanarQ8PairB (m : Nat) : BVec (m + 5) :=
  .cons false (.cons false (.cons true (.cons true (.cons false (bvecZero m)))))

theorem bvecCount11_zero_left : ∀ {N : Nat} (y : BVec N), bvecCount11 (bvecZero N) y = 0
  | 0, .nil => rfl
  | _ + 1, .cons _ ys => by simp [bvecZero, bvecCount11, bvecCount11_zero_left ys]

theorem algebraic_q8_vs_geometric_volume_separation (m : Nat) :
    (generatesRingQ8 (coplanarQ8PairA m) (coplanarQ8PairB m) = true ∧
     bvecCount11 (coplanarQ8PairA m) (coplanarQ8PairB m) = 0 ∧
     bvecCM4 (coplanarQ8PairA m) (coplanarQ8PairB m) = 0) ∧
    (let a5 : BVec 5 := .cons true (.cons true (.cons false (.cons false (.cons false .nil))))
     let b5 : BVec 5 := .cons true (.cons false (.cons true (.cons true (.cons true .nil))))
     let a6 : BVec 6 := .cons false (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))
     let b6 : BVec 6 := .cons true (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))
     generatesRingQ8 a5 b5 = true ∧
     (bvecCount01 a5 b5, bvecCount10 a5 b5, bvecCount11 a5 b5) = (3, 1, 1) ∧
     bvecCM4 a5 b5 = 96 ∧
     generatesRingQ8 a6 b6 = true ∧
     (bvecCount01 a6 b6, bvecCount10 a6 b6, bvecCount11 a6 b6) = (2, 2, 2) ∧
     bvecCM4 a6 b6 = 256) := by
  refine ⟨⟨?_, ?_, ?_⟩, by decide⟩
  · simp [generatesRingQ8, coplanarQ8PairA, coplanarQ8PairB, inEvenRingSubspace, ringSymp,
          ringOmega, bvecXor, bvecRotLeft, bvecSnoc, bvecAnd, bvecOddPopcnt,
          bvecXor_self, bvecSnoc_zero_succ, bvecAnd_zero_left, bvecAnd_cons_false_zero_left,
          bvecOddPopcnt_zero]
  · simp [coplanarQ8PairA, coplanarQ8PairB, bvecCount11, bvecCount11_zero_left]
  · rw [bvecCM4_eq_32_abc]
    have hc : bvecCount11 (coplanarQ8PairA m) (coplanarQ8PairB m) = 0 := by
      simp [coplanarQ8PairA, coplanarQ8PairB, bvecCount11, bvecCount11_zero_left]
    rw [hc]; omega

/-- Minimal translatable 3D ring packet on `N = m + 7 ≥ 7`:
    `A = e_0 ⊕ e_2 ⊕ e_3 ⊕ e_5`, `B = e_1 ⊕ e_2`, `C = A ⊕ B = e_0 ⊕ e_1 ⊕ e_3 ⊕ e_5`. -/
def minimalPacketA (m : Nat) : BVec (m + 7) :=
  .cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (bvecZero m)))))))

def minimalPacketB (m : Nat) : BVec (m + 7) :=
  .cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (bvecZero m)))))))

theorem bvecCount01_zero_both : ∀ {N : Nat}, bvecCount01 (bvecZero N) (bvecZero N) = 0
  | 0 => rfl
  | _ + 1 => by simp [bvecZero, bvecCount01, bvecCount01_zero_both]

theorem bvecCount10_zero_both : ∀ {N : Nat}, bvecCount10 (bvecZero N) (bvecZero N) = 0
  | 0 => rfl
  | _ + 1 => by simp [bvecZero, bvecCount10, bvecCount10_zero_both]

theorem minimal_packet_base_properties (m : Nat) :
    generatesRingQ8 (minimalPacketA m) (minimalPacketB m) = true ∧
    bvecCount01 (minimalPacketA m) (minimalPacketB m) = 1 ∧
    bvecCount10 (minimalPacketA m) (minimalPacketB m) = 3 ∧
    bvecCount11 (minimalPacketA m) (minimalPacketB m) = 1 ∧
    bvecCM4 (minimalPacketA m) (minimalPacketB m) = 96 := by
  have hc01 : bvecCount01 (minimalPacketA m) (minimalPacketB m) = 1 := by
    simp [minimalPacketA, minimalPacketB, bvecCount01, bvecCount01_zero_both]
  have hc10 : bvecCount10 (minimalPacketA m) (minimalPacketB m) = 3 := by
    simp [minimalPacketA, minimalPacketB, bvecCount10, bvecCount10_zero_both]
  have hc11 : bvecCount11 (minimalPacketA m) (minimalPacketB m) = 1 := by
    simp [minimalPacketA, minimalPacketB, bvecCount11, bvecCount11_zero_left]
  refine ⟨?_, hc01, hc10, hc11, ?_⟩
  · simp [generatesRingQ8, minimalPacketA, minimalPacketB, inEvenRingSubspace, ringSymp,
          ringOmega, bvecXor, bvecRotLeft, bvecSnoc, bvecAnd, bvecOddPopcnt,
          bvecXor_self, bvecSnoc_zero_succ, bvecAnd_zero_left, bvecAnd_cons_false_zero_left,
          bvecOddPopcnt_zero]
  · rw [bvecCM4_eq_32_abc, hc01, hc10, hc11]; rfl

/-- Universal theorem for **every** `N = m + 7 ≥ 7` and **every** cyclic shift `S^k` (`k ∈ ℕ`):
    the minimal translatable 3D packet `(S^k A, S^k B)` lies in `E_N`, generates `Q_8` under `ω_N`,
    and has exact overlap counts `(1, 3, 1)` and positive volume `CM_4 = 96 > 0`. -/
theorem minimal_3d_packet_all_n_ge_7_and_shifts (m k : Nat) :
    let Ak := bvecRotRightIter k (minimalPacketA m)
    let Bk := bvecRotRightIter k (minimalPacketB m)
    generatesRingQ8 Ak Bk = true ∧
    (bvecCount01 Ak Bk, bvecCount10 Ak Bk, bvecCount11 Ak Bk) = (1, 3, 1) ∧
    bvecCM4 Ak Bk = 96 := by
  induction k with
  | zero =>
    rcases minimal_packet_base_properties m with ⟨hq8, h01, h10, h11, hcm⟩
    exact ⟨hq8, by simp [bvecRotRightIter, h01, h10, h11], hcm⟩
  | succ k ih =>
    rcases ih with ⟨hq8, hcounts, hcm⟩
    let Ak := bvecRotRightIter k (minimalPacketA m)
    let Bk := bvecRotRightIter k (minimalPacketB m)
    rcases bvecCounts_rotRight Ak Bk with ⟨r01, r10, r11⟩
    have hq8' : generatesRingQ8 (bvecRotRight Ak) (bvecRotRight Bk) = true := by
      rw [generatesRingQ8_rotRight]; exact hq8
    have hc' : (bvecCount01 (bvecRotRight Ak) (bvecRotRight Bk),
                bvecCount10 (bvecRotRight Ak) (bvecRotRight Bk),
                bvecCount11 (bvecRotRight Ak) (bvecRotRight Bk)) = (1, 3, 1) := by
      rw [r01, r10, r11]; exact hcounts
    refine ⟨hq8', hc', ?_⟩
    simp only [bvecRotRightIter]
    rw [bvecCM4_eq_32_abc]
    change 32 * bvecCount01 (bvecRotRight Ak) (bvecRotRight Bk) *
                bvecCount10 (bvecRotRight Ak) (bvecRotRight Bk) *
                bvecCount11 (bvecRotRight Ak) (bvecRotRight Bk) = 96
    rw [r01, r10, r11, ← bvecCM4_eq_32_abc]
    exact hcm

/- Exact Minimality Proofs:
   (A) Even-weight parity law `a ≡ b ≡ c (mod 2)` forces `a + b + c = 3` (`(1, 1, 1)`) or `≥ 5`;
   (B) `(a, b, c) = (1, 1, 1)` cannot form `Q_8` on **any** ring `N ≥ 4` (`a + b + c ≥ 5` globally);
   (C) Inside **any** contiguous window of `≤ 5` ticks without wrap-around (`∀ N ≥ 7, ∀ k ∈ ℕ`),
       **zero** pairs in `E_N` satisfy both `generatesRingQ8` and `CM_4 > 0`. -/

theorem bvecOddPopcnt_eq_mod2 : ∀ {N : Nat} (x : BVec N),
    bvecOddPopcnt x = decide (bvecPopcnt x % 2 = 1)
  | 0, .nil => rfl
  | _ + 1, .cons b bs => by
    simp only [bvecOddPopcnt, bvecPopcnt, bvecOddPopcnt_eq_mod2 bs]
    cases b with
    | false => simp
    | true =>
      by_cases h : bvecPopcnt bs % 2 = 1
      · have h0 : (1 + bvecPopcnt bs) % 2 ≠ 1 := by omega
        simp [h, h0]
      · have h1 : (1 + bvecPopcnt bs) % 2 = 1 := by omega
        simp [h, h1]

theorem bvecCount_nonneg : ∀ {N : Nat} (u v : BVec N),
    0 ≤ bvecCount01 u v ∧ 0 ≤ bvecCount10 u v ∧ 0 ≤ bvecCount11 u v
  | 0, .nil, .nil => ⟨by decide, by decide, by decide⟩
  | _ + 1, .cons x xs, .cons y ys => by
    rcases bvecCount_nonneg xs ys with ⟨h1, h2, h3⟩
    simp only [bvecCount01, bvecCount10, bvecCount11]
    cases x <;> cases y <;> dsimp <;> exact ⟨by omega, by omega, by omega⟩

theorem even_subspace_abc_same_parity_and_min_sum {N : Nat} (u v : BVec N)
    (hu : inEvenRingSubspace u = true) (hv : inEvenRingSubspace v = true)
    (hPos : 0 < bvecCM4 u v) :
    let a := bvecCount01 u v
    let b := bvecCount10 u v
    let c := bvecCount11 u v
    a % 2 = c % 2 ∧ b % 2 = c % 2 ∧
    ((a = 1 ∧ b = 1 ∧ c = 1) ∨ 5 ≤ a + b + c) := by
  rcases bvec_hamming_distances_abc u v with ⟨hzu, hzv, _, _, _, _⟩
  rcases bvecCount_nonneg u v with ⟨ha0, hb0, hc0⟩
  rw [bvecCM4_eq_32_abc] at hPos
  have hzu_pop : bvecHamming (bvecZero N) u = bvecPopcnt u := by
    dsimp [bvecHamming]; rw [bvecXor_zero_left]
  have hzv_pop : bvecHamming (bvecZero N) v = bvecPopcnt v := by
    dsimp [bvecHamming]; rw [bvecXor_zero_left]
  have hu_even : bvecPopcnt u % 2 = 0 := by
    dsimp [inEvenRingSubspace] at hu
    rw [bvecOddPopcnt_eq_mod2] at hu
    by_cases h1 : bvecPopcnt u % 2 = 1
    · simp [h1] at hu
    · omega
  have hv_even : bvecPopcnt v % 2 = 0 := by
    dsimp [inEvenRingSubspace] at hv
    rw [bvecOddPopcnt_eq_mod2] at hv
    by_cases h1 : bvecPopcnt v % 2 = 1
    · simp [h1] at hv
    · omega
  have ha_pos : 1 ≤ bvecCount01 u v := by
    by_cases ha : 1 ≤ bvecCount01 u v
    · exact ha
    · have ha_z : bvecCount01 u v = 0 := by omega
      rw [ha_z] at hPos; simp at hPos
  have hb_pos : 1 ≤ bvecCount10 u v := by
    by_cases hb : 1 ≤ bvecCount10 u v
    · exact hb
    · have hb_z : bvecCount10 u v = 0 := by omega
      rw [hb_z] at hPos; simp at hPos
  have hc_pos : 1 ≤ bvecCount11 u v := by
    by_cases hc : 1 ≤ bvecCount11 u v
    · exact hc
    · have hc_z : bvecCount11 u v = 0 := by omega
      rw [hc_z] at hPos; simp at hPos
  dsimp only at hzu hzv ⊢
  rw [hzu_pop] at hzu
  rw [hzv_pop] at hzv
  refine ⟨by omega, by omega, ?_⟩
  omega

def bvecGetNat : {N : Nat} → BVec N → Nat → Bool
  | _, .nil, _ => false
  | _, .cons b _, 0 => b
  | _, .cons _ bs, i + 1 => bvecGetNat bs i

theorem bvecGetNat_snoc_lt : ∀ {N : Nat} (xs : BVec N) (a : Bool) (i : Nat),
    i < N → bvecGetNat (bvecSnoc xs a) i = bvecGetNat xs i
  | 0, .nil, _, _, hi => by omega
  | _ + 1, .cons _ _, _, 0, _ => rfl
  | _ + 1, .cons _ bs, a, i + 1, hi =>
    bvecGetNat_snoc_lt bs a i (Nat.lt_of_succ_lt_succ hi)

theorem bvecGetNat_rotLeft_lt : ∀ {N : Nat} (x : BVec (N + 1)) (i : Nat),
    i < N → bvecGetNat (bvecRotLeft x) i = bvecGetNat x (i + 1)
  | _, .cons b bs, i, hi => by
    dsimp [bvecRotLeft]
    rw [bvecGetNat_snoc_lt bs b i hi]
    rfl

theorem bvecRotLeftIter_shift : ∀ {N : Nat} (r : Nat) (x : BVec N),
    bvecRotLeftIter (r + 1) x = bvecRotLeftIter r (bvecRotLeft x)
  | _, 0, _ => rfl
  | _, r + 1, x => congrArg bvecRotLeft (bvecRotLeftIter_shift r x)

theorem bvecGetNat_rotLeftIter_zero : ∀ {N : Nat} (r : Nat) (x : BVec (N + 1)),
    r < N + 1 → bvecGetNat (bvecRotLeftIter r x) 0 = bvecGetNat x r
  | _, 0, _, _ => rfl
  | 0, r + 1, _, hr => by omega
  | _ + 1, r + 1, x, hr => by
    rw [bvecRotLeftIter_shift r x, bvecGetNat_rotLeftIter_zero r (bvecRotLeft x) (by omega),
        bvecGetNat_rotLeft_lt x r (by omega)]

theorem exists_common_bit_of_count11_pos : ∀ {N : Nat} (u v : BVec N),
    1 ≤ bvecCount11 u v → ∃ r : Nat, r < N ∧ bvecGetNat u r = true ∧ bvecGetNat v r = true
  | 0, .nil, .nil, h => by simp [bvecCount11] at h
  | N + 1, .cons x xs, .cons y ys, h => by
    by_cases hxy : x = true ∧ y = true
    · exact ⟨0, Nat.zero_lt_succ N, hxy.1, hxy.2⟩
    · have htail : 1 ≤ bvecCount11 xs ys := by
        simp only [bvecCount11] at h
        cases x <;> cases y <;> simp at hxy h <;> omega
      rcases exists_common_bit_of_count11_pos xs ys htail with ⟨r, hr, hru, hrv⟩
      exact ⟨r + 1, Nat.succ_lt_succ hr, hru, hrv⟩

theorem bvecPopcnt_zero : ∀ (N : Nat), bvecPopcnt (bvecZero N) = 0
  | 0 => rfl
  | N + 1 => by simp [bvecZero, bvecPopcnt, bvecPopcnt_zero N]

theorem bvecPopcnt_eq_zero_iff : ∀ {N : Nat} (x : BVec N),
    bvecPopcnt x = 0 ↔ x = bvecZero N
  | 0, .nil => ⟨fun _ => rfl, fun _ => rfl⟩
  | N + 1, .cons b bs => by
    constructor
    · intro h
      cases b with
      | true => simp [bvecPopcnt] at h
      | false =>
        have hbs0 : bvecPopcnt bs = 0 := by simp [bvecPopcnt] at h; exact h
        have hbs : bs = bvecZero N := (bvecPopcnt_eq_zero_iff bs).mp hbs0
        rw [hbs]; rfl
    · intro h
      rw [h]
      exact bvecPopcnt_zero (N + 1)

theorem popcnt1_cons_true_omega : ∀ {K : Nat} (xs : BVec (K + 2)),
    bvecPopcnt xs = 1 →
    ringOmega (.cons true xs) (.cons true xs) = true →
    xs = .cons true (bvecZero (K + 1)) ∨ xs = bvecSnoc (bvecZero (K + 1)) true
  | K, .cons true rest, hpop, _ => by
    have h0 : bvecPopcnt rest = 0 := by simp [bvecPopcnt] at hpop; omega
    have hz : rest = bvecZero (K + 1) := (bvecPopcnt_eq_zero_iff rest).mp h0
    exact Or.inl (by rw [hz])
  | 0, .cons false (.cons b1 .nil), hpop, _ => by
    cases b1 with
    | false => simp [bvecPopcnt] at hpop
    | true => exact Or.inr rfl
  | K + 1, .cons false (.cons b1 rest), hpop, hom => by
    cases b1 with
    | true =>
      have h0 : bvecPopcnt rest = 0 := by simp [bvecPopcnt] at hpop; omega
      have hz : rest = bvecZero (K + 1) := (bvecPopcnt_eq_zero_iff rest).mp h0
      subst hz
      simp [ringOmega, bvecRotLeft, bvecSnoc, bvecSnoc_zero_succ, bvecAnd,
            bvecAnd_zero_left, bvecOddPopcnt, bvecOddPopcnt_zero] at hom
    | false =>
      have hpop' : bvecPopcnt (.cons false rest) = 1 := by
        simp [bvecPopcnt] at hpop ⊢; exact hpop
      have hom' : ringOmega (.cons true (.cons false rest)) (.cons true (.cons false rest)) = true := by
        simp only [ringOmega, bvecRotLeft, bvecSnoc, bvecAnd, bvecOddPopcnt,
                   Bool.true_and, Bool.false_and, Bool.false_xor] at hom ⊢
        exact hom
      rcases popcnt1_cons_true_omega (.cons false rest) hpop' hom' with hL | hR
      · injection hL with hfalse _
        contradiction
      · refine Or.inr ?_
        dsimp [bvecZero, bvecSnoc]
        exact congrArg (BVec.cons false) hR

theorem bvecCount10_self : ∀ {N : Nat} (x : BVec N), bvecCount10 x x = 0
  | 0, .nil => rfl
  | _ + 1, .cons b bs => by cases b <;> simp [bvecCount10, bvecCount10_self bs]

theorem xor_first_last_omega_false (m : Nat) :
    let w : BVec (m + 4) :=
      .cons false (.cons true (bvecSnoc (bvecZero (m + 1)) true))
    ringOmega w w = false := by
  simp only [ringOmega, bvecRotLeft, bvecSnoc, bvecSnoc_zero_succ, bvecAnd,
             Bool.false_and, Bool.true_and, bvecOddPopcnt, Bool.false_xor]
  rw [show BVec.cons false (bvecSnoc (bvecZero m) true) = bvecSnoc (bvecZero (m + 1)) true from rfl,
      bvecAnd_snoc, bvecAnd_zero_left, Bool.and_false, bvecOddPopcnt_snoc, bvecOddPopcnt_zero]
  rfl

/-- Global support lower bound (`∀ N = m + 4 ≥ 4`): `(a, b, c) = (1, 1, 1)` can **never** satisfy
    `generatesRingQ8 u v = true`, hence **every** 3D `Q_8` pair on `N ≥ 4` with `CM_4 > 0` requires
    at least **`5` active sites** (`5 ≤ a + b + c`). -/
theorem ring_q8_positive_volume_requires_five_sites (m : Nat) (u v : BVec (m + 4))
    (hq8 : generatesRingQ8 u v = true) (hPos : 0 < bvecCM4 u v) :
    5 ≤ bvecCount01 u v + bvecCount10 u v + bvecCount11 u v := by
  have hu_ev : inEvenRingSubspace u = true := by
    dsimp [generatesRingQ8] at hq8; revert hq8; cases inEvenRingSubspace u <;> simp
  have hv_ev : inEvenRingSubspace v = true := by
    dsimp [generatesRingQ8] at hq8; revert hq8
    cases inEvenRingSubspace u <;> cases inEvenRingSubspace v <;> simp
  rcases even_subspace_abc_same_parity_and_min_sum u v hu_ev hv_ev hPos with ⟨_, _, hcases⟩
  rcases hcases with ⟨ha1, hb1, hc1⟩ | hge5
  · exfalso
    rcases exists_common_bit_of_count11_pos u v (by omega) with ⟨r, hr, hru, hrv⟩
    let u' := bvecRotLeftIter r u
    let v' := bvecRotLeftIter r v
    have hinv : ∀ k,
        generatesRingQ8 (bvecRotLeftIter k u) (bvecRotLeftIter k v) = generatesRingQ8 u v ∧
        bvecCount01 (bvecRotLeftIter k u) (bvecRotLeftIter k v) = bvecCount01 u v ∧
        bvecCount10 (bvecRotLeftIter k u) (bvecRotLeftIter k v) = bvecCount10 u v ∧
        bvecCount11 (bvecRotLeftIter k u) (bvecRotLeftIter k v) = bvecCount11 u v := by
      intro k
      induction k with
      | zero => exact ⟨rfl, rfl, rfl, rfl⟩
      | succ k ih =>
        rcases ih with ⟨iq, i01, i10, i11⟩
        let uk := bvecRotLeftIter k u
        let vk := bvecRotLeftIter k v
        have hq_rot : generatesRingQ8 (bvecRotLeft uk) (bvecRotLeft vk) = generatesRingQ8 uk vk := by
          have hs := generatesRingQ8_rotRight (bvecRotLeft uk) (bvecRotLeft vk)
          rw [bvecRotRight_rotLeft, bvecRotRight_rotLeft] at hs
          exact hs.symm
        rcases bvecCounts_rotLeft uk vk with ⟨c01, c10, c11⟩
        exact ⟨hq_rot.trans iq, c01.trans i01, c10.trans i10, c11.trans i11⟩
    rcases hinv r with ⟨hq8', ha1', hb1', hc1'⟩
    rw [hq8] at hq8'
    rw [ha1] at ha1'; rw [hb1] at hb1'; rw [hc1] at hc1'
    have hu0 : bvecGetNat (bvecRotLeftIter r u) 0 = true := by
      rw [bvecGetNat_rotLeftIter_zero r u hr]; exact hru
    have hv0 : bvecGetNat (bvecRotLeftIter r v) 0 = true := by
      rw [bvecGetNat_rotLeftIter_zero r v hr]; exact hrv
    generalize bvecRotLeftIter r u = uRot at ha1' hb1' hc1' hq8' hu0
    generalize bvecRotLeftIter r v = vRot at ha1' hb1' hc1' hq8' hv0
    match uRot, vRot with
    | .cons bu us, .cons bv vs =>
      dsimp [bvecGetNat] at hu0 hv0
      subst bu; subst bv
      simp only [bvecCount01, bvecCount10, bvecCount11] at ha1' hb1' hc1'
      rcases bvecCount_nonneg us vs with ⟨_, _, hc_nn⟩
      have hc0_tail : bvecCount11 us vs = 0 := by dsimp at hc1'; omega
      have hb1_tail : bvecCount10 us vs = 1 := by dsimp at hb1'; omega
      have ha1_tail : bvecCount01 us vs = 1 := by dsimp at ha1'; omega
      rcases bvec_hamming_distances_abc us vs with ⟨hzu_s, hzv_s, _, _, _, _⟩
      have hpop_us : bvecPopcnt us = 1 := by
        have hp : bvecHamming (bvecZero (m + 3)) us = bvecPopcnt us := by
          dsimp [bvecHamming]; rw [bvecXor_zero_left]
        rw [hp] at hzu_s; omega
      have hpop_vs : bvecPopcnt vs = 1 := by
        have hp : bvecHamming (bvecZero (m + 3)) vs = bvecPopcnt vs := by
          dsimp [bvecHamming]; rw [bvecXor_zero_left]
        rw [hp] at hzv_s; omega
      have hus_ne_vs : us ≠ vs := by
        intro heq; subst heq
        have hself : bvecCount10 us us = 0 := bvecCount10_self us
        omega
      have hom_u : ringOmega (.cons true us) (.cons true us) = true := by
        dsimp [generatesRingQ8] at hq8'
        revert hq8'
        cases inEvenRingSubspace (.cons true us) <;>
          cases inEvenRingSubspace (.cons true vs) <;>
          cases ringOmega (.cons true us) (.cons true us) <;> simp
      have hom_v : ringOmega (.cons true vs) (.cons true vs) = true := by
        dsimp [generatesRingQ8] at hq8'
        revert hq8'
        cases inEvenRingSubspace (.cons true us) <;>
          cases inEvenRingSubspace (.cons true vs) <;>
          cases ringOmega (.cons true us) (.cons true us) <;>
          cases ringOmega (.cons true vs) (.cons true vs) <;> simp
      have hom_w : ringOmega (bvecXor (.cons true us) (.cons true vs))
                             (bvecXor (.cons true us) (.cons true vs)) = true := by
        dsimp [generatesRingQ8] at hq8'
        revert hq8'
        cases inEvenRingSubspace (.cons true us) <;>
          cases inEvenRingSubspace (.cons true vs) <;>
          cases ringOmega (.cons true us) (.cons true us) <;>
          cases ringOmega (.cons true vs) (.cons true vs) <;>
          cases ringOmega (bvecXor (.cons true us) (.cons true vs))
                          (bvecXor (.cons true us) (.cons true vs)) <;> simp
      have hxor_fl : bvecXor (.cons true (bvecZero (m + 2))) (bvecSnoc (bvecZero (m + 2)) true) =
          .cons true (bvecSnoc (bvecZero (m + 1)) true) := by
        rw [bvecSnoc_zero_succ (m + 1) true]
        simp [bvecXor, bvecXor_zero_left]
      rcases popcnt1_cons_true_omega us hpop_us hom_u with rfl | rfl <;>
        rcases popcnt1_cons_true_omega vs hpop_vs hom_v with rfl | rfl
      · exact hus_ne_vs rfl
      · simp only [bvecXor, Bool.xor_self, hxor_fl] at hom_w
        rw [xor_first_last_omega_false m] at hom_w
        contradiction
      · rw [bvecXor_comm (.cons true _) (.cons true _)] at hom_w
        simp only [bvecXor, Bool.xor_self, hxor_fl] at hom_w
        rw [xor_first_last_omega_false m] at hom_w
        contradiction
      · exact hus_ne_vs rfl
  · exact hge5

/-- Embedding a 5-tick contiguous window `{0, 1, 2, 3, 4}` without wrap-around into `BVec (m + 7)`. -/
def embedWindow5 (m : Nat) (w : BVec 5) : BVec (m + 7) :=
  match w with
  | .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 .nil)))) =>
    .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons false (.cons false (bvecZero m)))))))

theorem embedWindow5_indep_of_m (m : Nat) (u v : BVec 5) :
    generatesRingQ8 (embedWindow5 m u) (embedWindow5 m v) =
      generatesRingQ8 (embedWindow5 0 u) (embedWindow5 0 v) ∧
    bvecCM4 (embedWindow5 m u) (embedWindow5 m v) =
      bvecCM4 (embedWindow5 0 u) (embedWindow5 0 v) := by
  match u, v with
  | .cons u0 (.cons u1 (.cons u2 (.cons u3 (.cons u4 .nil)))),
    .cons v0 (.cons v1 (.cons v2 (.cons v3 (.cons v4 .nil)))) =>
    refine ⟨?_, ?_⟩
    · simp [embedWindow5, generatesRingQ8, inEvenRingSubspace, ringSymp, ringOmega,
            bvecXor, bvecRotLeft, bvecSnoc, bvecAnd, bvecOddPopcnt,
            bvecXor_self, bvecSnoc_zero_succ, bvecAnd_zero_left, bvecAnd_cons_false_zero_left,
            bvecOddPopcnt_zero]
    · rw [bvecCM4_eq_32_abc, bvecCM4_eq_32_abc]
      simp [embedWindow5, bvecCount01, bvecCount10, bvecCount11,
            bvecCount01_zero_both, bvecCount10_zero_both, bvecCount11_zero_left]

theorem window5_zero_solutions_at_m0 :
    ((allBVec 5).all fun u => (allBVec 5).all fun v =>
      !(generatesRingQ8 (embedWindow5 0 u) (embedWindow5 0 v) &&
        decide (0 < bvecCM4 (embedWindow5 0 u) (embedWindow5 0 v)))) = true := by
  decide

/-- Contiguous window minimality (`∀ N = m + 7 ≥ 7` and **all** cyclic offsets `k ∈ ℕ`):
    no pair `(u, v)` supported inside a contiguous 5-tick window `{k, k+1, k+2, k+3, k+4} mod N`
    can simultaneously generate `Q_8` under `ω_N` and achieve positive 3D volume `CM_4 > 0`.
    Hence `5` active positions inside a `6`-tick window is the **strict minimum**. -/
theorem no_3d_q8_packet_in_five_tick_window_all_n_ge_7 (m k : Nat) (u5 v5 : BVec 5) :
    let uk := bvecRotRightIter k (embedWindow5 m u5)
    let vk := bvecRotRightIter k (embedWindow5 m v5)
    ¬ (generatesRingQ8 uk vk = true ∧ 0 < bvecCM4 uk vk) := by
  have hshift : ∀ r,
      generatesRingQ8 (bvecRotRightIter r (embedWindow5 m u5))
                      (bvecRotRightIter r (embedWindow5 m v5)) =
        generatesRingQ8 (embedWindow5 m u5) (embedWindow5 m v5) ∧
      bvecCM4 (bvecRotRightIter r (embedWindow5 m u5))
              (bvecRotRightIter r (embedWindow5 m v5)) =
        bvecCM4 (embedWindow5 m u5) (embedWindow5 m v5) := by
    intro r
    induction r with
    | zero => exact ⟨rfl, rfl⟩
    | succ r ih =>
      let ur := bvecRotRightIter r (embedWindow5 m u5)
      let vr := bvecRotRightIter r (embedWindow5 m v5)
      rcases bvecCounts_rotRight ur vr with ⟨c01, c10, c11⟩
      have hq : generatesRingQ8 (bvecRotRight ur) (bvecRotRight vr) = generatesRingQ8 ur vr :=
        generatesRingQ8_rotRight ur vr
      have hcm : bvecCM4 (bvecRotRight ur) (bvecRotRight vr) = bvecCM4 ur vr := by
        rw [bvecCM4_eq_32_abc, c01, c10, c11, ← bvecCM4_eq_32_abc]
      exact ⟨hq.trans ih.1, hcm.trans ih.2⟩
  rcases hshift k with ⟨hq_k, hcm_k⟩
  rcases embedWindow5_indep_of_m m u5 v5 with ⟨hq_m, hcm_m⟩
  change ¬ (generatesRingQ8 (bvecRotRightIter k (embedWindow5 m u5))
                            (bvecRotRightIter k (embedWindow5 m v5)) = true ∧
            0 < bvecCM4 (bvecRotRightIter k (embedWindow5 m u5))
                        (bvecRotRightIter k (embedWindow5 m v5)))
  rw [hq_k, hq_m, hcm_k, hcm_m]
  have hall := window5_zero_solutions_at_m0
  rw [List.all_eq_true] at hall
  have hu := hall u5 (mem_allBVec u5)
  rw [List.all_eq_true] at hu
  have huv := hu v5 (mem_allBVec v5)
  intro ⟨h1, h2⟩
  have hd : decide (0 < bvecCM4 (embedWindow5 0 u5) (embedWindow5 0 v5)) = true := decide_eq_true h2
  rw [h1, hd] at huv
  contradiction

/-- Independent support predicate for a contiguous 5-tick cyclic window `{k, ..., k + 4} mod (m + 7)`:
    after pulling back by `rot_N⁻ᵏ` (`bvecRotLeftIter k`), every bit index `5 ≤ i < m + 7` is `false`. -/
def supportedInShifted5Window (m k : Nat) (x : BVec (m + 7)) : Prop :=
  ∀ i : Nat, 5 ≤ i → i < m + 7 → bvecGetNat (bvecRotLeftIter k x) i = false

theorem bvecZero_of_all_getNat_false : ∀ {M : Nat} (z : BVec M),
    (∀ j : Nat, j < M → bvecGetNat z j = false) → z = bvecZero M
  | 0, .nil, _ => rfl
  | M + 1, .cons b bs, h => by
    have hb : b = false := h 0 (Nat.zero_lt_succ M)
    have hbs : bs = bvecZero M :=
      bvecZero_of_all_getNat_false bs (fun j hj => h (j + 1) (Nat.succ_lt_succ hj))
    rw [hb, hbs]; rfl

theorem bvecRotRightIter_shift : ∀ {N : Nat} (r : Nat) (x : BVec N),
    bvecRotRightIter (r + 1) x = bvecRotRightIter r (bvecRotRight x)
  | _, 0, _ => rfl
  | _, r + 1, x => congrArg bvecRotRight (bvecRotRightIter_shift r x)

theorem bvecRotRightIter_rotLeftIter : ∀ {N : Nat} (k : Nat) (x : BVec N),
    bvecRotRightIter k (bvecRotLeftIter k x) = x
  | _, 0, _ => rfl
  | _, k + 1, x => by
    dsimp [bvecRotLeftIter]
    rw [bvecRotRightIter_shift, bvecRotRight_rotLeft, bvecRotRightIter_rotLeftIter k x]

theorem supportedInShifted5Window_eq_embedWindow5 (m k : Nat) (x : BVec (m + 7))
    (hSupp : supportedInShifted5Window m k x) :
    ∃ u5 : BVec 5, x = bvecRotRightIter k (embedWindow5 m u5) := by
  have h5 := hSupp 5 (by omega) (by omega)
  have h6 := hSupp 6 (by omega) (by omega)
  have htail : ∀ j : Nat, j < m → bvecGetNat (bvecRotLeftIter k x) (j + 7) = false :=
    fun j hj => hSupp (j + 7) (by omega) (by omega)
  have hform : ∃ u5 : BVec 5, bvecRotLeftIter k x = embedWindow5 m u5 := by
    generalize bvecRotLeftIter k x = y at h5 h6 htail
    match y with
    | .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 rest)))))) =>
      dsimp [bvecGetNat] at h5 h6
      have hrest : rest = bvecZero m :=
        bvecZero_of_all_getNat_false rest (fun j hj => by simpa [bvecGetNat] using htail j hj)
      subst h5; subst h6; subst hrest
      exact ⟨.cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 .nil)))), rfl⟩
  rcases hform with ⟨u5, hy⟩
  refine ⟨u5, ?_⟩
  rw [← bvecRotRightIter_rotLeftIter k x, hy]

/-- Coordinate-free corollary of 5-tick window impossibility: any `u, v : BVec (m + 7)` vanishing
    outside a common 5-tick cyclic window `{k, ..., k + 4} mod (m + 7)` cannot satisfy both
    `generatesRingQ8 u v = true` and `0 < bvecCM4 u v`. -/
theorem no_3d_q8_packet_supported_in_five_tick_window (m k : Nat) (u v : BVec (m + 7))
    (hu : supportedInShifted5Window m k u) (hv : supportedInShifted5Window m k v) :
    ¬ (generatesRingQ8 u v = true ∧ 0 < bvecCM4 u v) := by
  rcases supportedInShifted5Window_eq_embedWindow5 m k u hu with ⟨u5, rfl⟩
  rcases supportedInShifted5Window_eq_embedWindow5 m k v hv with ⟨v5, rfl⟩
  exact no_3d_q8_packet_in_five_tick_window_all_n_ge_7 m k u5 v5

-- ============================================================================
-- 5. 6D Negative Control on `N = 9`, Integer Schur Complement, and `Q_8` Holonomy
-- ============================================================================

/-- Origin-anchored Euclidean Gram entry `G(u, v) = popcnt(u ∧ v)`, satisfying
    `2 * G(u, v) = d_H(0, u) + d_H(0, v) - d_H(u, v)`. -/
theorem doubled_count11_eq_origin_hamming_gram {N : Nat} (u v : BVec N) :
    2 * bvecCount11 u v =
      (bvecHamming (bvecZero N) u : Int) +
      (bvecHamming (bvecZero N) v : Int) -
      (bvecHamming u v : Int) := by
  rcases bvec_hamming_distances_abc u v with ⟨h1, h2, _, h4, _, _⟩
  omega

def packetN9Vecs : Fin 6 → BVec 9
  | ⟨0, _⟩ => minimalPacketA 2
  | ⟨1, _⟩ => minimalPacketB 2
  | ⟨2, _⟩ => bvecXor (minimalPacketA 2) (minimalPacketB 2)
  | ⟨3, _⟩ => bvecRotRightIter 2 (minimalPacketA 2)
  | ⟨4, _⟩ => bvecRotRightIter 2 (minimalPacketB 2)
  | ⟨5, _⟩ => bvecXor (bvecRotRightIter 2 (minimalPacketA 2)) (bvecRotRightIter 2 (minimalPacketB 2))

def gram6N9 (i j : Fin 6) : Int :=
  bvecCount11 (packetN9Vecs i) (packetN9Vecs j)

def det6 (M : Fin 6 → Fin 6 → Int) : Int :=
  let sub (c : Nat) (r k : Nat) : Int :=
    let col := if k < c then k else k + 1
    if h1 : r + 1 < 6 then
      if h2 : col < 6 then M ⟨r + 1, h1⟩ ⟨col, h2⟩ else 0
    else 0
  let minor (c : Nat) : Int :=
    det5
      (sub c 0 0) (sub c 0 1) (sub c 0 2) (sub c 0 3) (sub c 0 4)
      (sub c 1 0) (sub c 1 1) (sub c 1 2) (sub c 1 3) (sub c 1 4)
      (sub c 2 0) (sub c 2 1) (sub c 2 2) (sub c 2 3) (sub c 2 4)
      (sub c 3 0) (sub c 3 1) (sub c 3 2) (sub c 3 3) (sub c 3 4)
      (sub c 4 0) (sub c 4 1) (sub c 4 2) (sub c 4 3) (sub c 4 4)
  M 0 0 * minor 0 - M 0 1 * minor 1 + M 0 2 * minor 2 -
  M 0 3 * minor 3 + M 0 4 * minor 4 - M 0 5 * minor 5

def adjGram6N9Rows : Array (Array Int) :=
  #[ #[ 48,   0, -24,   0,   0, -24],
     #[  0,  32,  -8,  -8,   8,   0],
     #[-24,  -8,  32,   8,  -8,   0],
     #[  0,  -8,   8,  32,  -8, -24],
     #[  0,   8,  -8,  -8,  32,   0],
     #[-24,   0,   0, -24,   0,  48] ]

def adjGram6N9 (i j : Fin 6) : Int :=
  (adjGram6N9Rows.getD i.val #[]).getD j.val 0

/-- Two-packet approach overlap at `d = 2` on `N = 9`:
    two minimal 3D packets shifted by `2` ticks overlap in support (`G(A_1, A_2) = 2`) and
    partially anticommute (`B_9(A_1, A_2) = B_9(A_1, B_2) = true`, `B_9(A_1, C_2) = false`), while
    their joint `6 × 6` Gram matrix has exact determinant `det6 G = 48 ≠ 0` and `adj(G) · G = 48 I_6`. -/
theorem n9_two_shifted_packets_det48_and_partial_anticommutator :
    (generatesRingQ8 (packetN9Vecs 0) (packetN9Vecs 1) == true) &&
    (generatesRingQ8 (packetN9Vecs 3) (packetN9Vecs 4) == true) &&
    (gram6N9 0 3 == 2) &&
    (ringSymp (packetN9Vecs 0) (packetN9Vecs 3) == true) &&
    (ringSymp (packetN9Vecs 0) (packetN9Vecs 4) == true) &&
    (ringSymp (packetN9Vecs 0) (packetN9Vecs 5) == false) &&
    (det6 gram6N9 == 48) &&
    ((List.finRange 6).all fun i =>
      (List.finRange 6).all fun j =>
        sumFin (fun k : Fin 6 => adjGram6N9 i k * gram6N9 k j) ==
          (if i == j then 48 else 0)) = true := by
  decide

theorem sumFin_swap6 (f : Fin 6 → Fin 6 → Int) :
    sumFin (fun k : Fin 6 => sumFin (fun j : Fin 6 => f k j)) =
      sumFin (fun j : Fin 6 => sumFin (fun k : Fin 6 => f k j)) := by
  dsimp [sumFin]
  omega

theorem sumFin_mul_right6 (u : Fin 6 → Int) (c : Int) :
    sumFin (fun k : Fin 6 => u k * c) = sumFin u * c := by
  dsimp [sumFin]
  grind

/-- Full integer rank `6` (`ker(G) = {0}`) of the two overlapping `N = 9` packets:
    if `G · v = 0` over `ℤ`, then `v = 0`. -/
theorem n9_two_shifted_packets_gram_trivial_kernel (v : Fin 6 → Int)
    (hKer : ∀ k : Fin 6, sumFin (fun j : Fin 6 => gram6N9 k j * v j) = 0) :
    ∀ i : Fin 6, v i = 0 := by
  have hadj_bool : ((List.finRange 6).all fun i =>
      (List.finRange 6).all fun j =>
        sumFin (fun k : Fin 6 => adjGram6N9 i k * gram6N9 k j) ==
          (if i == j then 48 else 0)) = true := by decide
  have hadj : ∀ i j : Fin 6,
      sumFin (fun k : Fin 6 => adjGram6N9 i k * gram6N9 k j) = if i = j then 48 else 0 := by
    intro i j
    rw [List.all_eq_true] at hadj_bool
    have hi := hadj_bool i (List.mem_finRange i)
    rw [List.all_eq_true] at hi
    have hij := hi j (List.mem_finRange j)
    simp only [beq_iff_eq] at hij
    by_cases heq : i = j
    · subst heq; simpa using hij
    · simp [heq] at hij ⊢; exact hij
  intro i
  have hzero : sumFin (fun k : Fin 6 => adjGram6N9 i k * sumFin (fun j : Fin 6 => gram6N9 k j * v j)) = 0 := by
    apply sumFin_eq_zero
    intro k
    rw [hKer k, Int.mul_zero]
  have hrewrite :
      sumFin (fun k : Fin 6 => adjGram6N9 i k * sumFin (fun j : Fin 6 => gram6N9 k j * v j)) =
        sumFin (fun j : Fin 6 => (if j = i then 48 * v j else 0)) := by
    have h1 : (fun k : Fin 6 => adjGram6N9 i k * sumFin (fun j : Fin 6 => gram6N9 k j * v j)) =
        (fun k : Fin 6 => sumFin (fun j : Fin 6 => (adjGram6N9 i k * gram6N9 k j) * v j)) := by
      funext k
      rw [← sumFin_mul_const_left]
      congr 1; funext j; grind
    rw [h1, sumFin_swap6]
    congr 1; funext j
    rw [sumFin_mul_right6, hadj i j]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  rw [hrewrite, sumFin_point_mass i (fun j => 48 * v j)] at hzero
  omega

/- Integer Schur-Complement Criterion for Exiting a 3D Local Frame. -/
def schurC00 (a11 a12 a22 : Int) : Int := a11 * a22 - a12 * a12
def schurC01 (a01 a02 a12 a22 : Int) : Int := -(a01 * a22 - a12 * a02)
def schurC02 (a01 a02 a11 a12 : Int) : Int := a01 * a12 - a11 * a02
def schurC11 (a00 a02 a22 : Int) : Int := a00 * a22 - a02 * a02
def schurC12 (a00 a01 a02 a12 : Int) : Int := -(a00 * a12 - a01 * a02)
def schurC22 (a00 a01 a11 : Int) : Int := a00 * a11 - a01 * a01

def schurIntNumerator (a00 a01 a02 a11 a12 a22 g0 g1 g2 g33 : Int) : Int :=
  let d3 := det3 a00 a01 a02 a01 a11 a12 a02 a12 a22
  let c00 := schurC00 a11 a12 a22
  let c01 := schurC01 a01 a02 a12 a22
  let c02 := schurC02 a01 a02 a11 a12
  let c11 := schurC11 a00 a02 a22
  let c12 := schurC12 a00 a01 a02 a12
  let c22 := schurC22 a00 a01 a11
  let quad :=
    c00 * g0 * g0 + c11 * g1 * g1 + c22 * g2 * g2 +
    2 * c01 * g0 * g1 + 2 * c02 * g0 * g2 + 2 * c12 * g1 * g2
  d3 * g33 - quad

/-- Exact integer Schur-complement polynomial identity and formal orthogonal-residual formula:
    1. `det(G_4) = (det G_3) * g_{33} - g^T adj(G_3) g = S_ℤ` for any symmetric `4 × 4` integer matrix;
    2. For `c = adj(G_3) · g` and `d = det(G_3)`, the formal integer vector `(c_0, c_1, c_2, -d)` is
       `G_4`-orthogonal to the first `3` rows and has formal quadratic value `(det G_3) · S_ℤ`
       (when `G_4` is the origin-anchored Gram matrix of four bit-tapes with `det G_3 > 0`, §8 proves
       `0 ≤ S_ℤ` and that the fourth tape leaves `span_ℚ{v0, v1, v2}` iff `S_ℤ > 0`). -/
theorem integer_schur_complement_3d_exit_criterion
    (a00 a01 a02 a11 a12 a22 g0 g1 g2 g33 : Int) :
    let d3 := det3 a00 a01 a02 a01 a11 a12 a02 a12 a22
    let c00 := schurC00 a11 a12 a22
    let c01 := schurC01 a01 a02 a12 a22
    let c02 := schurC02 a01 a02 a11 a12
    let c11 := schurC11 a00 a02 a22
    let c12 := schurC12 a00 a01 a02 a12
    let c22 := schurC22 a00 a01 a11
    let r0 := c00 * g0 + c01 * g1 + c02 * g2
    let r1 := c01 * g0 + c11 * g1 + c12 * g2
    let r2 := c02 * g0 + c12 * g1 + c22 * g2
    let S := schurIntNumerator a00 a01 a02 a11 a12 a22 g0 g1 g2 g33
    det4 a00 a01 a02 g0
         a01 a11 a12 g1
         a02 a12 a22 g2
         g0  g1  g2  g33 = S ∧
    (a00 * r0 + a01 * r1 + a02 * r2 - d3 * g0 = 0) ∧
    (a01 * r0 + a11 * r1 + a12 * r2 - d3 * g1 = 0) ∧
    (a02 * r0 + a12 * r1 + a22 * r2 - d3 * g2 = 0) ∧
    (a00 * r0 * r0 + a11 * r1 * r1 + a22 * r2 * r2 +
     2 * a01 * r0 * r1 + 2 * a02 * r0 * r2 + 2 * a12 * r1 * r2 -
     2 * d3 * (g0 * r0 + g1 * r1 + g2 * r2) + d3 * d3 * g33) = d3 * S := by
  dsimp [det4, det3, schurC00, schurC01, schurC02, schurC11, schurC12, schurC22, schurIntNumerator]
  refine ⟨by grind, by grind, by grind, by grind, by grind⟩

/- Spinor Loop Holonomy in `Q_8` and `Cl_{0,2}` (`span_ℤ{A, B, AB}`). -/
def q8ToFn (u : Q8) : Cl4Fn :=
  let (s, a, b) := u
  let sign : Int := if s then -1 else 1
  let targetMask : Nat :=
    match a, b with
    | false, false => 0
    | true, false  => 1
    | false, true  => 2
    | true, true   => 3
  fun m => if m = targetMask then sign else 0

def fnVec3 (vx vy vz : Int) : Cl4Fn :=
  fun m => if m = 1 then vx else if m = 2 then vy else if m = 3 then vz else 0

theorem cl4FnMul_fnOne_vec3 (vx vy vz : Int) :
    cl4FnMul (cl4FnMul fnOne (fnVec3 vx vy vz)) fnOne = fnVec3 vx vy vz := by
  funext m
  by_cases hlt : m < 16
  · have hc : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨
              m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp [cl4FnMul, fnOne, fnVec3, cl4BasisSign, popcnt4]; omega)
  · have h1m : m ≠ 1 := by omega
    have h2m : m ≠ 2 := by omega
    have h3m : m ≠ 3 := by omega
    simp [cl4FnMul, fnVec3, hlt, h1m, h2m, h3m]

/-- Exact loop holonomy theorem in `Q_8 / Cl_{0,2}`:
    1. Every `u ∈ Q_8` satisfies `u · u⁻¹ = +1`;
    2. Conjugation `u · v · u⁻¹` fixes all `v ∈ Q_8` **if and only if** `u ∈ {+1, -1}`
       (so spinor sheet-flip `-1` acts trivially on observables while remaining distinct from `+1`);
    3. On the 3D integer frame `span_ℤ{A, B, AB} ⊂ Cl_{0,2}`, `U_γ V U_γ⁻¹ = V` holds for all
       `(vx, vy, vz) ∈ ℤ³` **if and only if** `U_γ ∈ {+1, -1}` (a non-trivial 3D frame rotation
       arises if and only if `U_γ ∉ {+1, -1}`). -/
theorem q8_and_cl2_holonomy_trivial_iff_central_sign :
    (((allQ8.all fun u => q8Mul u (q8Inv u) == (false, false, false)) &&
      (allQ8.all fun u =>
        (allQ8.all fun v => q8Mul (q8Mul u v) (q8Inv u) == v) ==
          (u == (false, false, false) || u == (true, false, false)))) = true) ∧
    (∀ u : Q8,
      (∀ vx vy vz : Int,
        cl4FnMul (cl4FnMul (q8ToFn u) (fnVec3 vx vy vz)) (q8ToFn (q8Inv u)) =
          fnVec3 vx vy vz) ↔
      (u = (false, false, false) ∨ u = (true, false, false))) := by
  refine ⟨by decide, ?_⟩
  intro u
  rcases u with ⟨s, a, b⟩
  constructor
  · intro hFix
    cases a <;> cases b
    · cases s
      · exact Or.inl rfl
      · exact Or.inr rfl
    · have hA := congrFun (hFix 1 0 0) 1
      cases s <;> dsimp [cl4FnMul, q8ToFn, q8Inv, fnVec3, cl4BasisSign, popcnt4] at hA <;> omega
    · have hB := congrFun (hFix 0 1 0) 2
      cases s <;> dsimp [cl4FnMul, q8ToFn, q8Inv, fnVec3, cl4BasisSign, popcnt4] at hB <;> omega
    · have hA := congrFun (hFix 1 0 0) 1
      cases s <;> dsimp [cl4FnMul, q8ToFn, q8Inv, fnVec3, cl4BasisSign, popcnt4] at hA <;> omega
  · intro hScalar vx vy vz
    rcases hScalar with h1 | h2
    · injection h1 with hs hrest; injection hrest with ha hb
      subst hs; subst ha; subst hb
      have heq1 : q8ToFn (false, false, false) = fnOne := rfl
      have heq2 : q8ToFn (q8Inv (false, false, false)) = fnOne := rfl
      rw [heq1, heq2]
      exact cl4FnMul_fnOne_vec3 vx vy vz
    · injection h2 with hs hrest; injection hrest with ha hb
      subst hs; subst ha; subst hb
      have heq1 : q8ToFn (true, false, false) = fun m => (-1) * fnOne m := by
        funext m; by_cases hm : m = 0 <;> simp [q8ToFn, fnOne, hm]
      have heq2 : q8ToFn (q8Inv (true, false, false)) = fun m => (-1) * fnOne m := by
        funext m; by_cases hm : m = 0 <;> simp [q8ToFn, q8Inv, fnOne, hm]
      rw [heq1, heq2, cl4FnMul_scale_left, cl4FnMul_scale_right, cl4FnMul_scale_left,
          cl4FnMul_fnOne_vec3]
      funext m; grind

-- ============================================================================
-- 6. Active Causal Branching on Collision Bit `s` (Closing Sign Passivity)
-- ============================================================================

/-- Deterministic outgoing continuation impulse selected by the node's collision-trigger bit `s`. -/
def nextAction (st : Ring3State) : BVec 3 :=
  if st.2 then ring3B else ring3A

/-- Autonomous causal step executing the `s`-selected continuation `nextAction st` on `st`. -/
def activeBranchStep (st : Ring3State) : Ring3State :=
  ring3Trans (nextAction st) st

/-- Active causal separation of histories `AB` vs `BA`:
    from **any** start `st0 = (q0, s0)`, applying `B` then `A` vs `A` then `B` produces the
    **identical** unsigned ring occupancy `q`, yet lands on **opposite** trigger branches
    (`s_{AB} ≠ s_{BA}`), emits **opposite** `nextAction` impulses, and diverges in unsigned ring
    occupancy `(activeBranchStep _).1` at the very next autonomous tick. -/
theorem ab_vs_ba_active_branch_separation (st0 : Ring3State) :
    let stAB := ring3Trans ring3A (ring3Trans ring3B st0)
    let stBA := ring3Trans ring3B (ring3Trans ring3A st0)
    stAB.1 = stBA.1 ∧
    stAB.2 = !stBA.2 ∧
    stAB.2 ≠ stBA.2 ∧
    nextAction stAB ≠ nextAction stBA ∧
    (activeBranchStep stAB).1 ≠ (activeBranchStep stBA).1 := by
  match st0 with
  | (.cons q0 (.cons q1 (.cons q2 .nil)), s0) =>
    cases q0 <;> cases q1 <;> cases q2 <;> cases s0 <;> decide

/-- Double impulse vs quadruple return for every non-zero generator `x ∈ E_3 \ {0}` (`{011, 110, 101}`):
    - `advance (ring3Trans x) 2 st0 = (q0, !s0)` restores the unsigned ring `q0` while flipping the
      active continuation branch (`nextAction` and next unsigned occupancy both flip);
    - `advance (ring3Trans x) 1` and `advance (ring3Trans x) 3` move `q0` away (`≠ q0`);
    - `advance (ring3Trans x) 4 st0 = st0` (`T_x^[4] = id`, exact minimal period `4`). -/
theorem double_impulse_inverts_branch_quadruple_restores (x : BVec 3) (st0 : Ring3State)
    (hEven : inEvenRingSubspace x = true) (hNz : x ≠ bvecZero 3) :
    (advance (ring3Trans x) 1 st0).1 ≠ st0.1 ∧
    advance (ring3Trans x) 2 st0 = (st0.1, !st0.2) ∧
    nextAction (advance (ring3Trans x) 2 st0) ≠ nextAction st0 ∧
    (activeBranchStep (advance (ring3Trans x) 2 st0)).1 ≠ (activeBranchStep st0).1 ∧
    (advance (ring3Trans x) 3 st0).1 ≠ st0.1 ∧
    advance (ring3Trans x) 4 st0 = st0 := by
  match x with
  | .cons x0 (.cons x1 (.cons x2 .nil)) =>
    cases x0 <;> cases x1 <;> cases x2
    · exact False.elim (hNz rfl)
    · simp [inEvenRingSubspace, bvecOddPopcnt] at hEven
    · simp [inEvenRingSubspace, bvecOddPopcnt] at hEven
    · match st0 with
      | (.cons q0 (.cons q1 (.cons q2 .nil)), s0) =>
        cases q0 <;> cases q1 <;> cases q2 <;> cases s0 <;> decide
    · simp [inEvenRingSubspace, bvecOddPopcnt] at hEven
    · match st0 with
      | (.cons q0 (.cons q1 (.cons q2 .nil)), s0) =>
        cases q0 <;> cases q1 <;> cases q2 <;> cases s0 <;> decide
    · match st0 with
      | (.cons q0 (.cons q1 (.cons q2 .nil)), s0) =>
        cases q0 <;> cases q1 <;> cases q2 <;> cases s0 <;> decide
    · simp [inEvenRingSubspace, bvecOddPopcnt] at hEven

-- ============================================================================
-- 7. Bridge `twoSiteBareStep ↔ evenPair ↔ χ_{-3}(n)` and Breakdown on `N = 5`
-- ============================================================================

def roleToVec3 (f : Option Bool → Bool) : BVec 3 :=
  .cons (f none) (.cons (f (some false)) (.cons (f (some true)) .nil))

def vec3ToRole (v : BVec 3) : Option Bool → Bool
  | none       => bvecGetNat v 0
  | some false => bvecGetNat v 1
  | some true  => bvecGetNat v 2

/-- Exact bit-for-bit bridge from `twoSiteBareStep false true` (`ReturnToDoubleCover.lean`)
    to `bvecRotLeft`, `evenPair` / `evenPairInv`, `ringOmega`, and `q8Mul`:
    1. Pullback of any `BVec 3` role mask along `twoSiteBareStep false true` is `bvecRotLeft` (`rot_3⁻¹`);
    2. `evenPair` and `evenPairInv` form an explicit two-sided `𝔽_2`-linear bijection `Bool × Bool ≃ E_3`;
    3. Central extension multiplication with `ringOmega (evenPair a b) (evenPair c d)` coincides
       with `q8Mul (s, a, b) (t, c, d)` **bit-for-bit** on all `8 × 8 = 64` pairs. -/
theorem twoSiteBareStep_pullback_and_evenPair_q8_bridge :
    (∀ v : BVec 3,
      roleToVec3 (fun r => vec3ToRole v (twoSiteBareStep false true r)) = bvecRotLeft v) ∧
    (∀ a b c d : Bool,
      inEvenRingSubspace (evenPair a b) = true ∧
      evenPairInv (evenPair a b) = (a, b) ∧
      evenPair (xor a c) (xor b d) = bvecXor (evenPair a b) (evenPair c d)) ∧
    (∀ v : BVec 3,
      inEvenRingSubspace v = true → evenPair (evenPairInv v).1 (evenPairInv v).2 = v) ∧
    (∀ x y : Q8,
      let (s, a, b) := x
      let (t, c, d) := y
      (xor (xor s t) (ringOmega (evenPair a b) (evenPair c d)), xor a c, xor b d) = q8Mul x y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    match v with
    | .cons v0 (.cons v1 (.cons v2 .nil)) =>
      cases v0 <;> cases v1 <;> cases v2 <;> rfl
  · intro a b c d
    cases a <;> cases b <;> cases c <;> cases d <;> exact ⟨rfl, rfl, rfl⟩
  · intro v hv
    match v with
    | .cons v0 (.cons v1 (.cons v2 .nil)) =>
      cases v0 <;> cases v1 <;> cases v2 <;> simp [inEvenRingSubspace, bvecOddPopcnt] at hv
      all_goals rfl
  · intro x y
    rcases x with ⟨s, a, b⟩; rcases y with ⟨t, c, d⟩
    cases s <;> cases a <;> cases b <;> cases t <;> cases c <;> cases d <;> rfl

/-- Dirichlet character `χ_{-3}(n) ∈ {0, 1, -1}` (`n % 3 = 1 ↦ 1`, `n % 3 = 2 ↦ -1`, `n % 3 = 0 ↦ 0`).
    Honest scope note: `chiThree` measures only the unsigned `ℤ_3` orientation of the bare 3-cycle
    (`period 3`); it neither reads the self-return diagonal `ω(x, x)` nor realizes the period-4
    double return of the collision automaton `T_x`. -/
def chiThree (n : Nat) : Int :=
  match n % 3 with
  | 1 => 1
  | 2 => -1
  | _ => 0

def allThreeRoles : List (Option Bool) := [none, some false, some true]

def roleAdvanceCoincidence (n : Nat) (u v : BVec 3) : Int :=
  allThreeRoles.foldl (fun acc r =>
    acc + if vec3ToRole u r && vec3ToRole v (advance (twoSiteBareStep false true) n r) then 1 else 0
  ) 0

def roleAdvanceAsymmetry (n : Nat) (u v : BVec 3) : Int :=
  roleAdvanceCoincidence n u v - roleAdvanceCoincidence n v u

theorem advance_twoSiteBareStep_mod3 (n : Nat) (r : Option Bool) :
    advance (twoSiteBareStep false true) n r =
      advance (twoSiteBareStep false true) (n % 3) r := by
  have hClosed : advance (twoSiteBareStep false true) 3 r = r :=
    bare_exchanged_role_three_cycle (by decide : false ≠ true) r
  have hdiv : n = (n / 3) * 3 + n % 3 := by omega
  conv => lhs; rw [hdiv]
  exact periodic_remainder (twoSiteBareStep false true) r 3 (n / 3) (n % 3) hClosed

/-- For **every** `n : Nat`, the difference of forward and reverse role coincidences after `n`
    actual steps `advance (twoSiteBareStep false true) n` on every cyclic neighbor pair of `E_3 \ {0}`
    equals `chiThree n`. -/
theorem twoSiteBareStep_asymmetry_eq_chiThree (n : Nat) :
    roleAdvanceAsymmetry n (evenPair true false) (evenPair false true) = chiThree n ∧
    roleAdvanceAsymmetry n (evenPair false true) (evenPair true true) = chiThree n ∧
    roleAdvanceAsymmetry n (evenPair true true) (evenPair true false) = chiThree n := by
  have hRed : ∀ u v : BVec 3,
      roleAdvanceAsymmetry n u v = roleAdvanceAsymmetry (n % 3) u v := by
    intro u v
    dsimp [roleAdvanceAsymmetry, roleAdvanceCoincidence, allThreeRoles]
    rw [advance_twoSiteBareStep_mod3 n none,
        advance_twoSiteBareStep_mod3 n (some false),
        advance_twoSiteBareStep_mod3 n (some true)]
  rw [hRed, hRed, hRed]
  have hrem : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hrem with hr | hr | hr <;> (rw [chiThree, hr]; decide)

/-- Complete multiplicativity `chiThree (m * n) = chiThree m * chiThree n` for **all** `m, n : Nat`. -/
theorem chiThree_multiplicative (m n : Nat) :
    chiThree (m * n) = chiThree m * chiThree n := by
  let qm := m / 3
  let rm := m % 3
  let qn := n / 3
  let rn := n % 3
  have hm : m = 3 * qm + rm := by dsimp [qm, rm]; omega
  have hn : n = 3 * qn + rn := by dsimp [qn, rn]; omega
  have hprod : m * n = 3 * (3 * qm * qn + qm * rn + rm * qn) + rm * rn := by
    rw [hm, hn]; grind
  have hmod : (m * n) % 3 = (rm * rn) % 3 := by omega
  have hrm : rm = 0 ∨ rm = 1 ∨ rm = 2 := by dsimp [rm]; omega
  have hrn : rn = 0 ∨ rn = 1 ∨ rn = 2 := by dsimp [rn]; omega
  unfold chiThree
  rw [hmod]
  change (match (rm * rn) % 3 with | 1 => (1 : Int) | 2 => -1 | _ => 0) =
         (match rm with | 1 => 1 | 2 => -1 | _ => 0) *
         (match rn with | 1 => 1 | 2 => -1 | _ => 0)
  rcases hrm with r0 | r1 | r2 <;> rcases hrn with s0 | s1 | s2
  · rw [r0, s0]; decide
  · rw [r0, s1]; decide
  · rw [r0, s2]; decide
  · rw [r1, s0]; decide
  · rw [r1, s1]; decide
  · rw [r1, s2]; decide
  · rw [r2, s0]; decide
  · rw [r2, s1]; decide
  · rw [r2, s2]; decide

def ringLagCoincidence {N : Nat} (n : Nat) (u v : BVec N) : Int :=
  (bvecPopcnt (bvecAnd u (bvecRotLeftIter n v)) : Int)

def ringLagAsymmetry {N : Nat} (n : Nat) (u v : BVec N) : Int :=
  ringLagCoincidence n u v - ringLagCoincidence n v u

/-- Breakdown of multiplicativity on `N = 5` for the coplanar `Q_8` pair `A = {0, 1}`, `B = {2, 3}`
    (`generatesRingQ8 = true`, `CM_4 = 0`): `D_5(1) = 1` and `D_5(2) = 1`, yet
    `D_5(4) = -1 ≠ D_5(2) * D_5(2) = 1`. -/
theorem n5_coplanar_lag_asymmetry_breaks_multiplicativity :
    let a5 := coplanarQ8PairA 0
    let b5 := coplanarQ8PairB 0
    (ringLagAsymmetry 1 (evenPair true false) (evenPair false true) == chiThree 1) &&
    (ringLagAsymmetry 2 (evenPair true false) (evenPair false true) == chiThree 2) &&
    (ringLagAsymmetry 1 a5 b5 == 1) &&
    (ringLagAsymmetry 2 a5 b5 == 1) &&
    (ringLagAsymmetry 4 a5 b5 == -1) &&
    (ringLagAsymmetry 4 a5 b5 != ringLagAsymmetry 2 a5 b5 * ringLagAsymmetry 2 a5 b5) = true := by
  decide

-- ============================================================================
-- 8. Integer Gram Determinant Squeeze Lemma (`0 ≤ det G_4 < 1 ⇒ det G_4 = 0`)
-- ============================================================================

/-- Sum of squared integer site-wise residuals `∑_p (r0 v0_p + r1 v1_p + r2 v2_p - d3 v3_p)^2`
    over all `N` bit positions (`∀ N ∈ ℕ`). -/
def bvecQuadResidual : {N : Nat} → Int → Int → Int → Int →
    BVec N → BVec N → BVec N → BVec N → Int
  | _, _, _, _, _, .nil, .nil, .nil, .nil => 0
  | _, r0, r1, r2, d3, .cons b0 s0, .cons b1 s1, .cons b2 s2, .cons b3 s3 =>
    let w := (if b0 then r0 else 0) + (if b1 then r1 else 0) +
             (if b2 then r2 else 0) - (if b3 then d3 else 0)
    w * w + bvecQuadResidual r0 r1 r2 d3 s0 s1 s2 s3

theorem bvecQuadResidual_nonneg : ∀ {N : Nat} (r0 r1 r2 d3 : Int) (v0 v1 v2 v3 : BVec N),
    0 ≤ bvecQuadResidual r0 r1 r2 d3 v0 v1 v2 v3
  | 0, _, _, _, _, .nil, .nil, .nil, .nil => by simp [bvecQuadResidual]
  | _ + 1, r0, r1, r2, d3, .cons b0 s0, .cons b1 s1, .cons b2 s2, .cons b3 s3 => by
    simp only [bvecQuadResidual]
    have hsq := int_sq_nonneg
      ((if b0 then r0 else 0) + (if b1 then r1 else 0) +
       (if b2 then r2 else 0) - (if b3 then d3 else 0))
    have ih := bvecQuadResidual_nonneg r0 r1 r2 d3 s0 s1 s2 s3
    omega

/-- `bvecQuadResidual = 0` holds **if and only if** the exact integer linear relation
    `r0 v0_p + r1 v1_p + r2 v2_p = d3 v3_p` holds at **every** bit position `p < N`. -/
theorem bvecQuadResidual_eq_zero_iff_sitewise :
    ∀ {N : Nat} (r0 r1 r2 d3 : Int) (v0 v1 v2 v3 : BVec N),
      bvecQuadResidual r0 r1 r2 d3 v0 v1 v2 v3 = 0 ↔
        ∀ p : Nat, p < N →
          (if bvecGetNat v0 p then r0 else 0) +
          (if bvecGetNat v1 p then r1 else 0) +
          (if bvecGetNat v2 p then r2 else 0) =
          (if bvecGetNat v3 p then d3 else 0)
  | 0, _, _, _, _, .nil, .nil, .nil, .nil =>
    ⟨fun _ _ hp => by omega, fun _ => rfl⟩
  | N + 1, r0, r1, r2, d3, .cons b0 s0, .cons b1 s1, .cons b2 s2, .cons b3 s3 => by
    let w : Int := (if b0 then r0 else 0) + (if b1 then r1 else 0) +
                   (if b2 then r2 else 0) - (if b3 then d3 else 0)
    have hsq : 0 ≤ w * w := int_sq_nonneg w
    have htail : 0 ≤ bvecQuadResidual r0 r1 r2 d3 s0 s1 s2 s3 :=
      bvecQuadResidual_nonneg r0 r1 r2 d3 s0 s1 s2 s3
    have ih := bvecQuadResidual_eq_zero_iff_sitewise r0 r1 r2 d3 s0 s1 s2 s3
    constructor
    · intro hz
      change w * w + bvecQuadResidual r0 r1 r2 d3 s0 s1 s2 s3 = 0 at hz
      have hwsq : w * w = 0 := by omega
      have hres0 : bvecQuadResidual r0 r1 r2 d3 s0 s1 s2 s3 = 0 := by omega
      have hw0 : w = 0 := by
        rcases Int.mul_eq_zero.mp hwsq with h | h <;> exact h
      intro p hp
      cases p with
      | zero =>
        change (if b0 then r0 else 0) + (if b1 then r1 else 0) +
               (if b2 then r2 else 0) - (if b3 then d3 else 0) = 0 at hw0
        cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp [bvecGetNat] at hw0 ⊢ <;> omega
      | succ q =>
        exact ih.mp hres0 q (Nat.lt_of_succ_lt_succ hp)
    · intro hall
      have h0 := hall 0 (Nat.zero_lt_succ N)
      have hw0 : w = 0 := by
        change (if b0 then r0 else 0) + (if b1 then r1 else 0) +
               (if b2 then r2 else 0) - (if b3 then d3 else 0) = 0
        cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp [bvecGetNat] at h0 ⊢ <;> omega
      have hres0 : bvecQuadResidual r0 r1 r2 d3 s0 s1 s2 s3 = 0 :=
        ih.mpr (fun q hq => hall (q + 1) (Nat.succ_lt_succ hq))
      change w * w + bvecQuadResidual r0 r1 r2 d3 s0 s1 s2 s3 = 0
      rw [hw0, hres0]; rfl

theorem bvecQuadResidual_eq_gram_quadratic :
    ∀ {N : Nat} (r0 r1 r2 d3 : Int) (v0 v1 v2 v3 : BVec N),
      bvecQuadResidual r0 r1 r2 d3 v0 v1 v2 v3 =
        bvecCount11 v0 v0 * r0 * r0 +
        bvecCount11 v1 v1 * r1 * r1 +
        bvecCount11 v2 v2 * r2 * r2 +
        2 * bvecCount11 v0 v1 * r0 * r1 +
        2 * bvecCount11 v0 v2 * r0 * r2 +
        2 * bvecCount11 v1 v2 * r1 * r2 -
        2 * d3 * (bvecCount11 v0 v3 * r0 + bvecCount11 v1 v3 * r1 + bvecCount11 v2 v3 * r2) +
        d3 * d3 * bvecCount11 v3 v3
  | 0, _, _, _, _, .nil, .nil, .nil, .nil => by simp [bvecQuadResidual, bvecCount11]
  | _ + 1, r0, r1, r2, d3, .cons b0 s0, .cons b1 s1, .cons b2 s2, .cons b3 s3 => by
    simp only [bvecQuadResidual, bvecCount11,
               bvecQuadResidual_eq_gram_quadratic r0 r1 r2 d3 s0 s1 s2 s3]
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> dsimp <;> grind

theorem bvecCount11_symm : ∀ {N : Nat} (x y : BVec N),
    bvecCount11 x y = bvecCount11 y x
  | 0, .nil, .nil => rfl
  | _ + 1, .cons x xs, .cons y ys => by
    simp only [bvecCount11, bvecCount11_symm xs ys]
    cases x <;> cases y <;> rfl

/-- Integer Gram determinant squeeze theorem (`∀ N ∈ ℕ`, exact coefficients):
    for any four bit-tapes `v0, v1, v2, v3 : BVec N` whose 3D base `(v0, v1, v2)` has positive
    `3 × 3` Gram determinant `0 < d3`:
    1. `(d3 : Int) * det G_4` equals the non-negative sum of squared integer residuals
       `bvecQuadResidual`, hence **`0 ≤ det G_4`**;
    2. **Any** strict upper bound `det G_4 < 1` (equivalently `S_ℤ < 1`) **automatically forces
       exact `det G_4 = 0`**, `S_ℤ = 0`, and `bvecQuadResidual = 0` (so `d3 · v3 = r0 · v0 + r1 · v1 + r2 · v2`
       at every bit position `p < N`, placing `v3` in the origin-anchored 3D rational linear span
       `span_ℚ{v0, v1, v2}`). -/
theorem bvec_gram4_nonneg_and_integer_squeeze {N : Nat} (v0 v1 v2 v3 : BVec N)
    (hd3 : 0 < det3 (bvecCount11 v0 v0) (bvecCount11 v0 v1) (bvecCount11 v0 v2)
                    (bvecCount11 v1 v0) (bvecCount11 v1 v1) (bvecCount11 v1 v2)
                    (bvecCount11 v2 v0) (bvecCount11 v2 v1) (bvecCount11 v2 v2)) :
    let a00 := bvecCount11 v0 v0
    let a01 := bvecCount11 v0 v1
    let a02 := bvecCount11 v0 v2
    let a11 := bvecCount11 v1 v1
    let a12 := bvecCount11 v1 v2
    let a22 := bvecCount11 v2 v2
    let g0  := bvecCount11 v0 v3
    let g1  := bvecCount11 v1 v3
    let g2  := bvecCount11 v2 v3
    let g33 := bvecCount11 v3 v3
    let d3  := det3 a00 a01 a02 a01 a11 a12 a02 a12 a22
    let r0  := schurC00 a11 a12 a22 * g0 + schurC01 a01 a02 a12 a22 * g1 + schurC02 a01 a02 a11 a12 * g2
    let r1  := schurC01 a01 a02 a12 a22 * g0 + schurC11 a00 a02 a22 * g1 + schurC12 a00 a01 a02 a12 * g2
    let r2  := schurC02 a01 a02 a11 a12 * g0 + schurC12 a00 a01 a02 a12 * g1 + schurC22 a00 a01 a11 * g2
    let S   := schurIntNumerator a00 a01 a02 a11 a12 a22 g0 g1 g2 g33
    let G4  := det4 (bvecCount11 v0 v0) (bvecCount11 v0 v1) (bvecCount11 v0 v2) (bvecCount11 v0 v3)
                    (bvecCount11 v1 v0) (bvecCount11 v1 v1) (bvecCount11 v1 v2) (bvecCount11 v1 v3)
                    (bvecCount11 v2 v0) (bvecCount11 v2 v1) (bvecCount11 v2 v2) (bvecCount11 v2 v3)
                    (bvecCount11 v3 v0) (bvecCount11 v3 v1) (bvecCount11 v3 v2) (bvecCount11 v3 v3)
    G4 = S ∧
    d3 * G4 = bvecQuadResidual r0 r1 r2 d3 v0 v1 v2 v3 ∧
    0 ≤ G4 ∧
    (G4 < 1 ↔ G4 = 0) ∧
    (G4 < 1 → G4 = 0 ∧ S = 0 ∧ bvecQuadResidual r0 r1 r2 d3 v0 v1 v2 v3 = 0) := by
  have sym10 := bvecCount11_symm v1 v0
  have sym20 := bvecCount11_symm v2 v0
  have sym21 := bvecCount11_symm v2 v1
  have sym30 := bvecCount11_symm v3 v0
  have sym31 := bvecCount11_symm v3 v1
  have sym32 := bvecCount11_symm v3 v2
  rw [sym10, sym20, sym21] at hd3
  dsimp only
  rw [sym10, sym20, sym21, sym30, sym31, sym32]
  rcases integer_schur_complement_3d_exit_criterion
      (bvecCount11 v0 v0) (bvecCount11 v0 v1) (bvecCount11 v0 v2)
      (bvecCount11 v1 v1) (bvecCount11 v1 v2) (bvecCount11 v2 v2)
      (bvecCount11 v0 v3) (bvecCount11 v1 v3) (bvecCount11 v2 v3) (bvecCount11 v3 v3) with
    ⟨hDetEqS, _, _, _, hNormEq⟩
  let a00 := bvecCount11 v0 v0; let a01 := bvecCount11 v0 v1; let a02 := bvecCount11 v0 v2
  let a11 := bvecCount11 v1 v1; let a12 := bvecCount11 v1 v2; let a22 := bvecCount11 v2 v2
  let g0 := bvecCount11 v0 v3; let g1 := bvecCount11 v1 v3; let g2 := bvecCount11 v2 v3
  let g33 := bvecCount11 v3 v3
  let d3 := det3 a00 a01 a02 a01 a11 a12 a02 a12 a22
  let r0 := schurC00 a11 a12 a22 * g0 + schurC01 a01 a02 a12 a22 * g1 + schurC02 a01 a02 a11 a12 * g2
  let r1 := schurC01 a01 a02 a12 a22 * g0 + schurC11 a00 a02 a22 * g1 + schurC12 a00 a01 a02 a12 * g2
  let r2 := schurC02 a01 a02 a11 a12 * g0 + schurC12 a00 a01 a02 a12 * g1 + schurC22 a00 a01 a11 * g2
  let S := schurIntNumerator a00 a01 a02 a11 a12 a22 g0 g1 g2 g33
  have hd3_pos : 0 < d3 := hd3
  have hQuad := bvecQuadResidual_eq_gram_quadratic r0 r1 r2 d3 v0 v1 v2 v3
  have hQuadNonneg := bvecQuadResidual_nonneg r0 r1 r2 d3 v0 v1 v2 v3
  have hd3G4 : d3 * S = bvecQuadResidual r0 r1 r2 d3 v0 v1 v2 v3 := by
    rw [hQuad]
    exact hNormEq.symm
  have hS_nonneg : 0 ≤ S :=
    Classical.byContradiction fun hlt => by
      have hge1 : 1 ≤ -S := by omega
      have hmul : d3 * 1 ≤ d3 * (-S) :=
        Int.mul_le_mul_of_nonneg_left hge1 (by omega)
      have hneg : d3 * (-S) = -(d3 * S) := by grind
      omega
  rw [hDetEqS]
  change S = S ∧
    d3 * S = bvecQuadResidual r0 r1 r2 d3 v0 v1 v2 v3 ∧
    0 ≤ S ∧
    (S < 1 ↔ S = 0) ∧
    (S < 1 → S = 0 ∧ S = 0 ∧ bvecQuadResidual r0 r1 r2 d3 v0 v1 v2 v3 = 0)
  refine ⟨rfl, hd3G4, hS_nonneg, ⟨fun h => by omega, fun h => by omega⟩, ?_⟩
  intro hlt1
  have hz : S = 0 := by omega
  refine ⟨hz, hz, ?_⟩
  rw [← hd3G4, hz, Int.mul_zero]

end Distinguishability
