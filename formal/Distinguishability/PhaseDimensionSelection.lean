namespace Distinguishability

/-!
# Phase Dimension Selection, Spinor Teleport, CAR Bridges, and 3D vs 4D Controls

Machine-checked formalization in Lean 4 (zero unproved holes, standard Lean 4 kernel foundations,
zero float) of the November 2026 synthesis connecting `prn-core` and `pm`:
1. Direct double-modulo spinor teleport `r = (n * p) % (2 * q)`;
2. Three-state unsigned spin gates `{0, +1, T - 1} mod T` (`16/16` 2-input Boolean gates at `T ≤ 3`);
3. Laplace `4:2:1` frame-shift invariance, top-down counter-spin Tower of Hanoi (`odd & even n`),
   and the `u128` Sierpinski doubt-gap shield;
4. Coordinate-free hypercube Cayley–Menger volume law `cm4({0, u, v, u ⊕ v}) = 32 * a * b * c`;
5. Bitwise `Q_8` (`6 XOR + 3 AND` operations) and the abstract 6-step Dedekind–Hamilton incompatibility
   (`X^2 = -1` + associativity ⇒ anticommutativity ⇒ incompatibility of 7 double-return conditions);
6. Exact `Cl_{0,4}` identities: `X_m^2 = (-1)^(m(m+1)/2)` (`popcnt & 3`), integer CAR fermionic
   bridges `f, f†`, 3D Hurwitz rotor `W_3` (`W_3^3 = -1`, permuting the 3 axes `A ↦ B ↦ AB ↦ A`),
   and the even-subalgebra `Cl_{0,4}^+(ℚ) ≅ ℍ_+ ⊕ ℍ_-` decomposition `U = Π_+ + I_-` of the
   4D rational negative control `U = (1 + AB)(1 + CD) / 2`.
-/

-- ============================================================================
-- 1. Direct Spinor Teleport r = (n * p) % (2 * q)
-- ============================================================================

def spinorResidue (n p q : Nat) : Nat :=
  (n * p) % (2 * q)

theorem spinor_teleport_double_return (n p q : Nat) :
    spinorResidue (n + 2 * q) p q = spinorResidue n p q := by
  unfold spinorResidue
  have h : (n + 2 * q) * p = n * p + p * (2 * q) := by
    rw [Nat.add_mul, Nat.mul_comm (2 * q) p]
  rw [h, Nat.add_mul_mod_self_right]

theorem spinor_teleport_single_return_inverts_sheet (k q : Nat) (hq : 0 < q) :
    spinorResidue q (2 * k + 1) q = q := by
  unfold spinorResidue
  have h1 : q * (2 * k + 1) = q + k * (2 * q) := by grind
  have hlt : q < 2 * q := by omega
  rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

theorem spinor_teleport_additive (n1 n2 p q : Nat) :
    spinorResidue (n1 + n2) p q =
      (spinorResidue n1 p q + spinorResidue n2 p q) % (2 * q) := by
  unfold spinorResidue
  rw [Nat.add_mul, Nat.add_mod]

-- ============================================================================
-- 2. Three-State Spin Gate {0, +1, T - 1} mod T (16/16 Boolean Gates for T ≤ 3)
-- ============================================================================

def validSpin (T s : Nat) : Bool :=
  decide (s = 0 ∨ s = 1 % T ∨ s = (T - 1) % T)

def evalSpinGate (T s0 s1 outMask : Nat) (x0 x1 : Bool) : Bool :=
  let b0 := if x0 then 1 else 0
  let b1 := if x1 then 1 else 0
  let ph := (s0 * b0 + s1 * b1) % T
  ((outMask >>> ph) &&& 1) == 1

def matchesTruthMask (T s0 s1 outMask truthMask : Nat) : Bool :=
  [false, true].all fun x0 =>
    [false, true].all fun x1 =>
      let idx := (if x1 then 2 else 0) + (if x0 then 1 else 0)
      let want := ((truthMask >>> idx) &&& 1) == 1
      evalSpinGate T s0 s1 outMask x0 x1 == want

def realizableAtTLe3 (truthMask : Nat) : Bool :=
  [1, 2, 3].any fun T =>
    (List.range T).any fun s0 =>
      validSpin T s0 &&
      (List.range T).any fun s1 =>
        validSpin T s1 &&
        (List.range (1 <<< T)).any fun outMask =>
          matchesTruthMask T s0 s1 outMask truthMask

theorem three_state_spins_solve_all_16_gates :
    (List.range 16).all realizableAtTLe3 = true := by
  decide

-- ============================================================================
-- 3. Laplace 4:2:1, Top-Down Counter-Spin Hanoi, and Sierpinski Doubt-Gap
-- ============================================================================

theorem laplace_frame_shift_invariant (omega0 delta : Int) (m : Nat) :
    let w2 := omega0 * (2 ^ m : Int) - delta
    let w1 := omega0 * (2 ^ (m + 1) : Int) - delta
    let w0 := omega0 * (2 ^ (m + 2) : Int) - delta
    w0 - 3 * w1 + 2 * w2 = 0 := by
  intro w2 w1 w0
  have h1 : (2 ^ (m + 1) : Int) = 2 * (2 ^ m : Int) := by
    rw [Int.pow_succ]; omega
  have h2 : (2 ^ (m + 2) : Int) = 4 * (2 ^ m : Int) := by
    rw [show m + 2 = (m + 1) + 1 by omega, Int.pow_succ, h1]; omega
  dsimp [w0, w1, w2]
  rw [h1, h2]
  grind

theorem sierpinski_senior_exceeds_gap (k : Nat) :
    2 ^ k - 1 < 2 ^ k ∧ 2 ^ k + (2 ^ k - 1) = 2 ^ (k + 1) - 1 := by
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hsucc : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
    rw [Nat.pow_succ]; omega
  omega

def readoutSierpinskiNum : List Int → Nat → Int
  | [], _ => 0
  | v :: vs, k => v * (2 ^ k : Int) + readoutSierpinskiNum vs (k + 1)

def readoutFoldStep (acc : Int) (k : Nat) (vk : Int) : Int :=
  vk * (2 ^ k : Int) + acc

theorem readout_fold_matches_sierpinski (choices : List Int) :
    (choices.zipIdx.foldl (fun acc (vk, k) => readoutFoldStep acc k vk) 0) =
      readoutSierpinskiNum choices 0 := by
  have gen : ∀ (xs : List Int) (k : Nat) (acc : Int),
      ((xs.zipIdx k).foldl (fun a (vk, j) => readoutFoldStep a j vk) acc) =
        acc + readoutSierpinskiNum xs k := by
    intro xs
    induction xs with
    | nil =>
      intro k acc
      simp [readoutSierpinskiNum]
    | cons v vs ih =>
      intro k acc
      simp only [List.zipIdx_cons, List.foldl_cons, readoutSierpinskiNum]
      rw [ih (k + 1) (readoutFoldStep acc k v)]
      dsimp [readoutFoldStep]
      omega
  simpa using gen choices 0 0

/- Top-down counter-spin Tower of Hanoi (`s_{n-1} = topSpin`, `s_{k-1} = (3 - s_k) % 3`):
   verify that binary carry `ctz(step)` moves every disk legally (smaller onto larger only)
   and lands the entire stack onto `targetPeg` for both odd and even `n` (`n = 1..5`). -/
def ctzNat : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, t =>
    if t % 2 == 1 then 0 else 1 + ctzNat fuel (t / 2)

def topDownSpin (n topSpin k : Nat) : Nat :=
  if (n - 1 - k) % 2 == 0 then topSpin % 3 else (3 - (topSpin % 3)) % 3

def checkHanoiRun (n targetPeg topSpin : Nat) : Bool :=
  let initPos := List.replicate n 0
  let totalSteps := (1 <<< n) - 1
  let rec loop (step : Nat) (fuel : Nat) (pos : List Nat) : Bool :=
    match fuel with
    | 0 => pos.all (· == targetPeg)
    | fuel' + 1 =>
      let k := ctzNat n step
      let src := pos.getD k 0
      let dst := (src + topDownSpin n topSpin k) % 3
      -- Legal move check: no smaller disk (< k) sits on either `src` or `dst`!
      let smallerClear := (List.range k).all fun j =>
        let pj := pos.getD j 0
        pj != src && pj != dst
      if !smallerClear then false
      else
        let pos' := pos.set k dst
        loop (step + 1) fuel' pos'
  loop 1 totalSteps initPos

theorem hanoi_top_down_solves_odd_and_even :
    ([1, 2, 3, 4, 5].all fun n =>
      checkHanoiRun n 2 2 && checkHanoiRun n 1 1) = true := by
  decide

-- ============================================================================
-- 4. Coordinate-Free Hypercube Volume Law: CM_4({0, u, v, u ⊕ v}) = 32 * a * b * c
-- ============================================================================

def det3 (m00 m01 m02 m10 m11 m12 m20 m21 m22 : Int) : Int :=
  m00 * (m11 * m22 - m12 * m21)
  - m01 * (m10 * m22 - m12 * m20)
  + m02 * (m10 * m21 - m11 * m20)

def det4 (a00 a01 a02 a03
          a10 a11 a12 a13
          a20 a21 a22 a23
          a30 a31 a32 a33 : Int) : Int :=
  a00 * det3 a11 a12 a13 a21 a22 a23 a31 a32 a33
  - a01 * det3 a10 a12 a13 a20 a22 a23 a30 a32 a33
  + a02 * det3 a10 a11 a13 a20 a21 a23 a30 a31 a33
  - a03 * det3 a10 a11 a12 a20 a21 a22 a30 a31 a32

def det5 (b00 b01 b02 b03 b04
          b10 b11 b12 b13 b14
          b20 b21 b22 b23 b24
          b30 b31 b32 b33 b34
          b40 b41 b42 b43 b44 : Int) : Int :=
  b00 * det4 b11 b12 b13 b14 b21 b22 b23 b24 b31 b32 b33 b34 b41 b42 b43 b44
  - b01 * det4 b10 b12 b13 b14 b20 b22 b23 b24 b30 b32 b33 b34 b40 b42 b43 b44
  + b02 * det4 b10 b11 b13 b14 b20 b21 b23 b24 b30 b31 b33 b34 b40 b41 b43 b44
  - b03 * det4 b10 b11 b12 b14 b20 b21 b22 b24 b30 b31 b32 b34 b40 b41 b42 b44
  + b04 * det4 b10 b11 b12 b13 b20 b21 b22 b23 b30 b31 b32 b33 b40 b41 b42 b43

def cayleyMenger4 (s01 s02 s03 s12 s13 s23 : Int) : Int :=
  det5 0   1   1   1   1
       1   0   s01 s02 s03
       1   s01 0   s12 s13
       1   s02 s12 0   s23
       1   s03 s13 s23 0

theorem xor_cayley_menger_eq_32_abc (a b c : Int) :
    cayleyMenger4 (b + c) (a + c) (a + b) (a + b) (a + c) (b + c) = 32 * a * b * c := by
  dsimp [cayleyMenger4, det5, det4, det3]
  grind

theorem disjoint_tapes_cm4_trap :
    cayleyMenger4 2 2 2 2 2 2 = 32 := by
  decide

-- ============================================================================
-- 5. Bitwise Q_8 (5 Gates) & Abstract 6-Step Dedekind–Hamilton Ceiling (k_max = 2)
-- ============================================================================

abbrev Q8 := Bool × Bool × Bool

def q8Mul (x y : Q8) : Q8 :=
  let (s, a, b) := x
  let (t, c, d) := y
  (xor (xor (xor (xor s t) (a && c)) (b && d)) (b && c), xor a c, xor b d)

def allQ8 : List Q8 :=
  [false, true].flatMap fun s =>
    [false, true].flatMap fun a =>
      [false, true].map fun b => (s, a, b)

theorem q8_mul_associative :
    (allQ8.all fun x => allQ8.all fun y => allQ8.all fun z =>
      q8Mul (q8Mul x y) z == q8Mul x (q8Mul y z)) = true := by
  decide

theorem q8_nonscalar_double_return :
    (allQ8.all fun x =>
      let (_, a, b) := x
      if a || b then q8Mul x x == (true, false, false) else q8Mul x x == (false, false, false)) = true := by
  decide

/- Abstract signed monoid: captures any associative periodic composition with polarity
   inversion `neg` (`-1 = neg one`), without assuming coordinates, matrices, or `Cl_{0,k}`! -/
structure SignedMonoid (α : Type) where
  mul : α → α → α
  one : α
  neg : α → α
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  neg_neg : ∀ x, neg (neg x) = x
  neg_mul : ∀ x y, mul (neg x) y = neg (mul x y)
  mul_neg : ∀ x y, mul x (neg y) = neg (mul x y)

theorem anticommute_of_double_return {α : Type} (M : SignedMonoid α) (A B : α)
    (hA : M.mul A A = M.neg M.one)
    (hB : M.mul B B = M.neg M.one)
    (hAB : M.mul (M.mul A B) (M.mul A B) = M.neg M.one) :
    M.mul B A = M.neg (M.mul A B) := by
  -- Multiply `(AB)(AB) = -1` on the left by `-A` and on the right by `-B`:
  have h1 : M.mul (M.neg A) A = M.one := by
    rw [M.neg_mul, hA, M.neg_neg]
  have h2 : M.mul B (M.neg B) = M.one := by
    rw [M.mul_neg, hB, M.neg_neg]
  calc
    M.mul B A
      = M.mul (M.mul (M.neg A) A) (M.mul (M.mul B A) (M.mul B (M.neg B))) := by
          rw [h1, h2, M.mul_one, M.one_mul]
    _ = M.mul (M.neg A) (M.mul (M.mul (M.mul A B) (M.mul A B)) (M.neg B)) := by
          simp only [M.mul_assoc]
    _ = M.mul (M.neg A) (M.mul (M.neg M.one) (M.neg B)) := by
          rw [hAB]
    _ = M.neg (M.mul A B) := by
          rw [M.neg_mul, M.mul_neg, M.neg_mul, M.one_mul, M.neg_neg]

theorem third_generator_commutes_with_pair {α : Type} (M : SignedMonoid α) (A B C : α)
    (hCA : M.mul C A = M.neg (M.mul A C))
    (hCB : M.mul C B = M.neg (M.mul B C)) :
    M.mul C (M.mul A B) = M.mul (M.mul A B) C := by
  calc
    M.mul C (M.mul A B)
      = M.mul (M.mul C A) B := by rw [← M.mul_assoc]
    _ = M.neg (M.mul A (M.mul C B)) := by rw [hCA, M.neg_mul, M.mul_assoc]
    _ = M.neg (M.neg (M.mul A (M.mul B C))) := by rw [hCB, M.mul_neg]
    _ = M.mul (M.mul A B) C := by rw [M.neg_neg, M.mul_assoc]

theorem universal_double_return_forbids_third_generator {α : Type} (M : SignedMonoid α)
    (hSign : M.neg M.one ≠ M.one)
    (A B C : α)
    (hA : M.mul A A = M.neg M.one)
    (hB : M.mul B B = M.neg M.one)
    (hC : M.mul C C = M.neg M.one)
    (hAB : M.mul (M.mul A B) (M.mul A B) = M.neg M.one)
    (hAC : M.mul (M.mul A C) (M.mul A C) = M.neg M.one)
    (hBC : M.mul (M.mul B C) (M.mul B C) = M.neg M.one)
    (hCAB : M.mul (M.mul C (M.mul A B)) (M.mul C (M.mul A B)) = M.neg M.one) :
    False := by
  have antiAC : M.mul C A = M.neg (M.mul A C) :=
    anticommute_of_double_return M A C hA hC hAC
  have antiCB : M.mul C B = M.neg (M.mul B C) :=
    anticommute_of_double_return M B C hB hC hBC
  have commCAB : M.mul C (M.mul A B) = M.mul (M.mul A B) C :=
    third_generator_commutes_with_pair M A B C antiAC antiCB
  have antiCAB : M.mul (M.mul A B) C = M.neg (M.mul C (M.mul A B)) :=
    anticommute_of_double_return M C (M.mul A B) hC hAB hCAB
  let X := M.mul C (M.mul A B)
  have eqNeg : M.neg X = X := by
    dsimp [X]
    rw [← antiCAB, ← commCAB]
  -- Multiply `neg X = X` on the right by `X` using `X * X = neg one`:
  have sqEq : M.mul (M.neg X) X = M.mul X X := congrArg (fun u => M.mul u X) eqNeg
  rw [M.neg_mul, hCAB, M.neg_neg] at sqEq
  exact hSign sqEq.symm

-- ============================================================================
-- 6. Exact Cl_{0,4} Algebra: popcnt & 3 Law, CAR Fermions, W_3 vs Control U
-- ============================================================================

def popcnt4 (m : Nat) : Nat :=
  (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) + ((m >>> 3) &&& 1)

def cl4BasisSign (m1 m2 : Nat) : Int :=
  let s0 := if ((m2 &&& 1) == 1) then popcnt4 (m1 >>> 1) else 0
  let s1 := if (((m2 >>> 1) &&& 1) == 1) then popcnt4 (m1 >>> 2) else 0
  let s2 := if (((m2 >>> 2) &&& 1) == 1) then popcnt4 (m1 >>> 3) else 0
  let overlaps := popcnt4 (m1 &&& m2)
  if (s0 + s1 + s2 + overlaps) % 2 == 1 then -1 else 1

theorem cl4_basis_associative :
    ((List.range 16).all fun m1 =>
      (List.range 16).all fun m2 =>
        (List.range 16).all fun m3 =>
          let s12 := cl4BasisSign m1 m2
          let m12 := m1 ^^^ m2
          let lhsS := s12 * cl4BasisSign m12 m3
          let lhsM := m12 ^^^ m3
          let s23 := cl4BasisSign m2 m3
          let m23 := m2 ^^^ m3
          let rhsS := cl4BasisSign m1 m23 * s23
          let rhsM := m1 ^^^ m23
          (lhsS == rhsS) && (lhsM == rhsM)) = true := by
  decide

theorem cl4_square_mod4_law :
    ((List.range 16).drop 1 |>.all fun mask =>
      let sqSign := cl4BasisSign mask mask
      let r := popcnt4 mask % 4
      (sqSign == -1) == (r == 1 || r == 2)) = true := by
  decide

abbrev Cl4 := Array Int

def cl4Zero : Cl4 := Array.replicate 16 0

def cl4Basis (mask : Nat) (c : Int := 1) : Cl4 :=
  (Array.replicate 16 0).set! mask c

def cl4Add (x y : Cl4) : Cl4 :=
  Array.ofFn fun (i : Fin 16) => x.getD i.val 0 + y.getD i.val 0

def cl4Sub (x y : Cl4) : Cl4 :=
  Array.ofFn fun (i : Fin 16) => x.getD i.val 0 - y.getD i.val 0

def cl4Scale (c : Int) (x : Cl4) : Cl4 :=
  Array.ofFn fun (i : Fin 16) => c * x.getD i.val 0

def cl4Mul (x y : Cl4) : Cl4 :=
  (List.range 16).foldl (fun acc m1 =>
    let c1 := x.getD m1 0
    if c1 == 0 then acc
    else
      (List.range 16).foldl (fun acc2 m2 =>
        let c2 := y.getD m2 0
        if c2 == 0 then acc2
        else
          let m := m1 ^^^ m2
          let s := cl4BasisSign m1 m2
          acc2.set! m (acc2.getD m 0 + s * c1 * c2)
      ) acc
  ) cl4Zero

def cl4One : Cl4 := cl4Basis 0 1
def genA : Cl4 := cl4Basis 1 1
def genB : Cl4 := cl4Basis 2 1
def genC : Cl4 := cl4Basis 4 1
def genD : Cl4 := cl4Basis 8 1
def genAB : Cl4 := cl4Mul genA genB
def genCD : Cl4 := cl4Mul genC genD
def genP : Cl4 := cl4Mul genAB genC          -- P = ABC
def genABCD : Cl4 := cl4Mul genAB genCD      -- Ω = ABCD

-- Scaled by 2 to stay in pure integers (`twoX = 2 * X`, so `twoX * twoY = 4 * (X * Y)`):
def twoEp : Cl4 := cl4Add cl4One genP        -- 2 * E_+ = 1 + ABC
def twoEm : Cl4 := cl4Sub cl4One genP        -- 2 * E_- = 1 - ABC
def twoF : Cl4 := cl4Mul genD twoEp          -- 2 * f   = D(1 + P)
def twoFdag : Cl4 := cl4Scale (-1) (cl4Mul genD twoEm) -- 2 * f† = -D(1 - P)

theorem car_fermion_and_path_identities :
    (cl4Mul twoF twoF == cl4Zero) &&
    (cl4Mul twoFdag twoFdag == cl4Zero) &&
    (cl4Add (cl4Mul twoF twoFdag) (cl4Mul twoFdag twoF) == cl4Scale 4 cl4One) &&
    (cl4Mul twoFdag twoF == cl4Scale 2 twoEp) &&
    (cl4Mul twoF twoFdag == cl4Scale 2 twoEm) &&
    (cl4Mul (cl4Sub twoF twoFdag) (cl4Sub twoF twoFdag) == cl4Scale (-4) cl4One) = true := by
  decide

-- Positive 3D Control: Hurwitz rotor `twoW3 = 2 * W_3 = 1 + A + B + AB` (permutes axes `A ↦ B ↦ AB ↦ A`)
def twoW3 : Cl4 := cl4Add (cl4Add cl4One genA) (cl4Add genB genAB)
def twoW3Inv : Cl4 := cl4Sub (cl4Sub cl4One genA) (cl4Add genB genAB)

theorem hurwitz_3d_axis_three_cycle :
    (cl4Mul twoW3 twoW3Inv == cl4Scale 4 cl4One) &&
    (cl4Mul (cl4Mul twoW3 twoW3) twoW3 == cl4Scale (-8) cl4One) &&
    (cl4Mul (cl4Mul twoW3 genA) twoW3Inv == cl4Scale 4 genB) &&
    (cl4Mul (cl4Mul twoW3 genB) twoW3Inv == cl4Scale 4 genAB) &&
    (cl4Mul (cl4Mul twoW3 genAB) twoW3Inv == cl4Scale 4 genA) = true := by
  decide

-- Negative 4D Control: `twoU = 2 * U = (1 + AB)(1 + CD) = 1 + AB + CD + ABCD`
def twoU : Cl4 := cl4Mul (cl4Add cl4One genAB) (cl4Add cl4One genCD)
def twoUInv : Cl4 := cl4Mul (cl4Sub cl4One genCD) (cl4Sub cl4One genAB)
def twoPiPlus : Cl4 := cl4Add cl4One genABCD
def twoPiMinus : Cl4 := cl4Sub cl4One genABCD
def twoIMinus : Cl4 := cl4Mul genAB twoPiMinus

theorem counterexample_4d_u_and_even_subalg_split :
    -- 1. Unit norm, U^2 = ABCD, U^4 = 1:
    (cl4Mul twoU twoUInv == cl4Scale 4 cl4One) &&
    (cl4Mul twoU twoU == cl4Scale 4 genABCD) &&
    (cl4Mul (cl4Mul twoU twoU) (cl4Mul twoU twoU) == cl4Scale 16 cl4One) &&
    -- 2. Decoupled 2 + 2 orbits (A -> B -> -A, C -> D -> -C):
    (cl4Mul (cl4Mul twoU genA) twoUInv == cl4Scale 4 genB) &&
    (cl4Mul (cl4Mul twoU genB) twoUInv == cl4Scale (-4) genA) &&
    (cl4Mul (cl4Mul twoU genC) twoUInv == cl4Scale 4 genD) &&
    (cl4Mul (cl4Mul twoU genD) twoUInv == cl4Scale (-4) genC) &&
    -- 3. Even-subalgebra Cl_{0,4}^+(ℚ) ≅ ℍ_+ ⊕ ℍ_- decomposition: U = 1 * Pi_+ + I_-:
    (cl4Mul twoPiPlus twoPiMinus == cl4Zero) &&
    (cl4Mul twoIMinus twoIMinus == cl4Scale (-2) twoPiMinus) &&
    (twoU == cl4Add twoPiPlus twoIMinus) = true := by
  decide

end Distinguishability
