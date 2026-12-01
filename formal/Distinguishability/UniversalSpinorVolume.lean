import Distinguishability.PhaseDimensionSelection
import Distinguishability.ReturnToDoubleCover

namespace Distinguishability

/-!
# UniversalSpinorVolume: Symbolic Proofs for All `k, m, W, n ∈ ℕ`

Upgrades all finite-size algebraic and combinatorial checks to universal theorems over `ℕ`
(zero unproved holes, standard Lean 4 kernel foundations, zero float):
1. **Universal Clifford Signed Basis Group of `Cl_{0,k}` (`∀ k, m ∈ ℕ`) & Constructive `Cl_{k,0}` Model:**
   - exact associativity of signed basis monomial multiplication for arbitrary generator count `k`;
   - universal square sign law `X_m^2 = -1 ↔ m % 4 ∈ {1, 2}` and `((m*(m+1))/2) % 2 = 1` for all `k, m ∈ ℕ`;
   - constructive non-vacuous model of `AnticommutingInvolutions (Fin k)` for every `k ∈ ℕ`;
   - exact group isomorphisms between `Q_8` and the signed basis monomial group of `Cl_{0,2}` (`8` blades),
     and between `Q_8 × ℤ_2` and the signed basis monomial group of `Cl_{0,3}` (`16` blades), including
     homomorphism, injectivity, and explicit surjectivity (`cl2ToQ8`, `cl3ToQ8Z2`).
2. **Universal Bit-Tape Width `W ∈ ℕ`, `K`-Input `XOR`, and Walsh Gram Rank `D = 2^k - 1` (`∀ k ≥ 1`):**
   - for any width `W` and tapes `u, v : List Bool` (`u.length = v.length`), Hamming-distance
     `cayleyMenger4` of `{0, u, v, u ⊕ v}` equals `32 * a * b * c`;
   - unit-spin `T = 2` ring computes `K`-input `XOR` for arbitrary `xs : List Bool`;
   - canonical `XOR`-closed Walsh family on `k` bits (`∀ k ∈ ℕ`) has exact weight `2^{k-1}` on every
     non-zero mask, origin-anchored doubled Hamming Gram entry `2^{k-1}(1 + δ_{ij})`, and trivial
     integer kernel (`ker = {0}`) on the concrete `(2^k - 1) × (2^k - 1)` matrix `walshGramMatrix k`.
3. **Universal Spinor Step-by-Step Teleport (`∀ n, p ∈ ℕ, q > 0`), Sierpinski Hole Exclusion (`∀ n ≥ 1`),
   and Symbolic Top-Down Counter-Spin Tower of Hanoi (`∀ n ∈ ℕ`):**
   - for every `n, p ∈ ℕ` and `0 < q`, `n` step-by-step wraps with sheet flips equal
     `((n * p) % q, ((n * p) % (2 * q)) ≥ q)`;
   - top-octave weight `2^{n-1} > 2^{n-1} - 1` keeps `2 * B_{top} > B_0 + B_1 + B_2`
     strictly outside the central collision hole for every height `n ≥ 1`;
   - recursive `hanoiMoves n s` and binary-carry `(ctzNat n t, topDownSpin n s (ctzNat n t))`
     coincide at every step `1 ≤ t < 2^n` (`hanoiMoves_eq_ctz_schedule`) and legally transfer
     all `n` disks to target peg in `2^n - 1` moves for every `n ∈ ℕ` (both odd and even `n`).
-/

-- ============================================================================
-- 1. Universal Clifford Basis Algebra `Cl_{0,k}` & `Cl_{k,0}` for All `k, m ∈ ℕ`
-- ============================================================================

def popcntBits : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + popcntBits bs

def oddPopcnt : List Bool → Bool
  | [] => false
  | b :: bs => xor b (oddPopcnt bs)

def xorBits : List Bool → List Bool → List Bool
  | x :: xs, y :: ys => xor x y :: xorBits xs ys
  | _, _ => []

theorem xorBits_assoc : ∀ (xs ys zs : List Bool),
    xorBits (xorBits xs ys) zs = xorBits xs (xorBits ys zs)
  | x :: xs, y :: ys, z :: zs => by
    simp only [xorBits, xorBits_assoc xs ys zs]
    cases x <;> cases y <;> cases z <;> rfl
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => by simp [xorBits]

theorem xorBits_length : ∀ (xs ys : List Bool),
    xs.length = ys.length → (xorBits xs ys).length = xs.length
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => by
    simp [xorBits, xorBits_length xs ys (Nat.succ.inj h)]

theorem xorBits_false_left : ∀ (xs : List Bool),
    xorBits (List.replicate xs.length false) xs = xs
  | [] => rfl
  | b :: bs => by simp [List.replicate, xorBits, xorBits_false_left bs]

theorem xorBits_false_right : ∀ (xs : List Bool),
    xorBits xs (List.replicate xs.length false) = xs
  | [] => rfl
  | b :: bs => by simp [List.replicate, xorBits, xorBits_false_right bs]

theorem xorBits_self : ∀ (xs : List Bool),
    xorBits xs xs = List.replicate xs.length false
  | [] => rfl
  | b :: bs => by simp [List.replicate, xorBits, xorBits_self bs]

theorem oddPopcnt_xorBits : ∀ (xs ys : List Bool),
    xs.length = ys.length →
    oddPopcnt (xorBits xs ys) = xor (oddPopcnt xs) (oddPopcnt ys)
  | [], [], _ => rfl
  | x :: xs, y :: ys, hlen => by
    have htail : xs.length = ys.length := Nat.succ.inj hlen
    simp only [xorBits, oddPopcnt, oddPopcnt_xorBits xs ys htail]
    cases x <;> cases y <;> cases oddPopcnt xs <;> cases oddPopcnt ys <;> rfl

theorem oddPopcnt_eq_mod2 : ∀ (xs : List Bool),
    oddPopcnt xs = decide (popcntBits xs % 2 = 1)
  | [] => rfl
  | b :: bs => by
    simp only [oddPopcnt, popcntBits, oddPopcnt_eq_mod2 bs]
    cases b with
    | false => simp
    | true =>
      by_cases h : popcntBits bs % 2 = 1
      · have h0 : (1 + popcntBits bs) % 2 ≠ 1 := by omega
        simp [h, h0]
      · have h1 : (1 + popcntBits bs) % 2 = 1 := by omega
        simp [h, h1]

def clNegSignParity : List Bool → List Bool → Bool
  | x :: xs, y :: ys =>
    xor (xor (x && y) (y && oddPopcnt xs)) (clNegSignParity xs ys)
  | _, _ => false

theorem clNegSignParity_cocycle : ∀ (xs ys zs : List Bool),
    xs.length = ys.length → ys.length = zs.length →
    xor (clNegSignParity xs ys) (clNegSignParity (xorBits xs ys) zs) =
      xor (clNegSignParity ys zs) (clNegSignParity xs (xorBits ys zs))
  | [], [], [], _, _ => rfl
  | x :: xs, y :: ys, z :: zs, hxy, hyz => by
    have hxy' : xs.length = ys.length := Nat.succ.inj hxy
    have hyz' : ys.length = zs.length := Nat.succ.inj hyz
    simp only [clNegSignParity, xorBits, oddPopcnt_xorBits xs ys hxy']
    have ih := clNegSignParity_cocycle xs ys zs hxy' hyz'
    revert ih
    generalize clNegSignParity xs ys = sxy
    generalize clNegSignParity (xorBits xs ys) zs = sxyz1
    generalize clNegSignParity ys zs = syz
    generalize clNegSignParity xs (xorBits ys zs) = sxyz2
    generalize oddPopcnt xs = ox
    generalize oddPopcnt ys = oy
    intro ih
    cases x <;> cases y <;> cases z <;> cases ox <;> cases oy <;>
      cases sxy <;> cases sxyz1 <;> cases syz <;> cases sxyz2 <;>
      first | rfl | contradiction

def clBladeMul (a b : Bool × List Bool) : Bool × List Bool :=
  (xor (xor a.1 b.1) (clNegSignParity a.2 b.2), xorBits a.2 b.2)

/-- Universal associativity of `Cl_{0,k}` signed basis multiplication for **every** `k ∈ ℕ`. -/
theorem cl_blade_mul_associative_all_k (a b c : Bool × List Bool)
    (hab : a.2.length = b.2.length) (hbc : b.2.length = c.2.length) :
    clBladeMul (clBladeMul a b) c = clBladeMul a (clBladeMul b c) := by
  rcases a with ⟨sa, xs⟩
  rcases b with ⟨sb, ys⟩
  rcases c with ⟨sc, zs⟩
  dsimp [clBladeMul] at *
  have hc := clNegSignParity_cocycle xs ys zs hab hbc
  apply Prod.ext
  · dsimp
    revert hc
    generalize clNegSignParity xs ys = p1
    generalize clNegSignParity (xorBits xs ys) zs = p2
    generalize clNegSignParity ys zs = q1
    generalize clNegSignParity xs (xorBits ys zs) = q2
    intro hc
    cases sa <;> cases sb <;> cases sc <;>
      cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;>
      first | rfl | contradiction
  · exact xorBits_assoc xs ys zs

/-- Universal square sign law for **every** `k ∈ ℕ` and every blade `xs`:
    `X_m^2 = -1` iff `m % 4 ∈ {1, 2}` where `m = popcntBits xs`. -/
theorem cl_square_sign_mod4_all_k : ∀ (xs : List Bool),
    clNegSignParity xs xs =
      decide (popcntBits xs % 4 = 1 ∨ popcntBits xs % 4 = 2)
  | [] => rfl
  | false :: xs => by
    simp [clNegSignParity, popcntBits, cl_square_sign_mod4_all_k xs]
  | true :: xs => by
    simp only [clNegSignParity, popcntBits, oddPopcnt_eq_mod2, cl_square_sign_mod4_all_k xs,
               Bool.true_and]
    generalize popcntBits xs = m
    by_cases hm4_0 : m % 4 = 0
    · have h2 : m % 2 ≠ 1 := by omega
      have h_prev : ¬ (m % 4 = 1 ∨ m % 4 = 2) := by omega
      have h_next : (1 + m) % 4 = 1 ∨ (1 + m) % 4 = 2 := by omega
      simp [h2, h_prev, h_next]
    · by_cases hm4_1 : m % 4 = 1
      · have h2 : m % 2 = 1 := by omega
        have h_prev : m % 4 = 1 ∨ m % 4 = 2 := Or.inl hm4_1
        have h_next : (1 + m) % 4 = 1 ∨ (1 + m) % 4 = 2 := by omega
        simp [h2, h_prev, h_next]
      · by_cases hm4_2 : m % 4 = 2
        · have h2 : m % 2 ≠ 1 := by omega
          have h_prev : m % 4 = 1 ∨ m % 4 = 2 := Or.inr hm4_2
          have h_next : ¬ ((1 + m) % 4 = 1 ∨ (1 + m) % 4 = 2) := by omega
          simp [h2, h_prev, h_next]
        · have h2 : m % 2 = 1 := by omega
          have h_prev : ¬ (m % 4 = 1 ∨ m % 4 = 2) := by omega
          have h_next : ¬ ((1 + m) % 4 = 1 ∨ (1 + m) % 4 = 2) := by omega
          simp [h2, h_prev, h_next]

theorem half_triangular_step (m : Nat) :
    (m + 1) * (m + 2) / 2 = m * (m + 1) / 2 + (m + 1) := by
  have hmul : (m + 1) * (m + 2) = m * (m + 1) + (m + 1) * 2 := by grind
  rw [hmul, Nat.add_mul_div_right _ _ (by omega : 0 < 2)]

theorem half_triangular_odd_iff_mod4 : ∀ (m : Nat),
    ((m * (m + 1) / 2) % 2 = 1) ↔ (m % 4 = 1 ∨ m % 4 = 2)
  | 0 => by decide
  | m + 1 => by
    have ih := half_triangular_odd_iff_mod4 m
    rw [half_triangular_step m]
    omega

def q8ToCl2 (x : Q8) : Bool × List Bool :=
  let (s, a, b) := x
  (s, [a, b])

def q8Z2ToCl3 (xz : Q8 × Bool) : Bool × List Bool :=
  let ((s, a, b), z) := xz
  let base : Bool × List Bool := (s, [a, b, false])
  if z then clBladeMul base (false, [true, true, true]) else base

theorem q8_iso_cl2_and_q8z2_iso_cl3 :
    ((allQ8.all fun x => allQ8.all fun y =>
        q8ToCl2 (q8Mul x y) == clBladeMul (q8ToCl2 x) (q8ToCl2 y)) &&
     ((allQ8.all fun x => allQ8.all fun y =>
        (q8ToCl2 x == q8ToCl2 y) == (x == y))) &&
     (let elems := allQ8.flatMap fun q => [(q, false), (q, true)]
      (elems.all fun u => elems.all fun v =>
        let prodQZ : Q8 × Bool := (q8Mul u.1 v.1, xor u.2 v.2)
        q8Z2ToCl3 prodQZ == clBladeMul (q8Z2ToCl3 u) (q8Z2ToCl3 v)) &&
      (elems.all fun u => elems.all fun v =>
        (q8Z2ToCl3 u == q8Z2ToCl3 v) == (u == v)))) = true := by
  decide

def cl2ToQ8 (s b0 b1 : Bool) : Q8 := (s, b0, b1)

def cl3ToQ8Z2 (s b0 b1 b2 : Bool) : Q8 × Bool :=
  if !b2 then
    ((s, b0, b1), false)
  else
    let p := clNegSignParity [!b0, !b1, false] [true, true, true]
    ((xor s p, !b0, !b1), true)

/-- Explicit surjectivity (right-inverse) of `q8ToCl2` onto all `8` signed masks `[b0, b1]`
    and of `q8Z2ToCl3` onto all `16` signed masks `[b0, b1, b2]`. -/
theorem q8_surjective_onto_cl2_and_cl3_blades :
    (∀ (s b0 b1 : Bool), q8ToCl2 (cl2ToQ8 s b0 b1) = (s, [b0, b1])) ∧
    (∀ (s b0 b1 b2 : Bool), q8Z2ToCl3 (cl3ToQ8Z2 s b0 b1 b2) = (s, [b0, b1, b2])) := by
  refine ⟨?_, ?_⟩
  · intro s b0 b1; rfl
  · intro s b0 b1 b2
    cases s <;> cases b0 <;> cases b1 <;> cases b2 <;> rfl

/- Constructive model of `AnticommutingInvolutions (Fin k)` (`Cl_{k,0}`, `R_i^2 = +1`)
   for **every** `k ∈ ℕ`, proving non-vacuity of `ReturnToDoubleCover` at all sizes `k`. -/
inductive BVec : Nat → Type where
  | nil : BVec 0
  | cons : Bool → BVec k → BVec (k + 1)
  deriving DecidableEq

def bvecZero : (k : Nat) → BVec k
  | 0 => .nil
  | k + 1 => .cons false (bvecZero k)

def bvecUnit : {k : Nat} → Fin k → BVec k
  | 0, i => Fin.elim0 i
  | k + 1, ⟨0, _⟩ => .cons true (bvecZero k)
  | _ + 1, ⟨i + 1, hi⟩ => .cons false (bvecUnit ⟨i, Nat.lt_of_succ_lt_succ hi⟩)

def bvecXor : {k : Nat} → BVec k → BVec k → BVec k
  | 0, .nil, .nil => .nil
  | _ + 1, .cons x xs, .cons y ys => .cons (xor x y) (bvecXor xs ys)

def bvecOddPopcnt : {k : Nat} → BVec k → Bool
  | 0, .nil => false
  | _ + 1, .cons x xs => xor x (bvecOddPopcnt xs)

def clPosParity : {k : Nat} → BVec k → BVec k → Bool
  | 0, .nil, .nil => false
  | _ + 1, .cons _ xs, .cons y ys =>
    xor (y && bvecOddPopcnt xs) (clPosParity xs ys)

theorem bvecXor_assoc : ∀ {k : Nat} (x y z : BVec k),
    bvecXor (bvecXor x y) z = bvecXor x (bvecXor y z)
  | 0, .nil, .nil, .nil => rfl
  | _ + 1, .cons x xs, .cons y ys, .cons z zs => by
    simp only [bvecXor, bvecXor_assoc xs ys zs]
    cases x <;> cases y <;> cases z <;> rfl

theorem bvecXor_comm : ∀ {k : Nat} (x y : BVec k),
    bvecXor x y = bvecXor y x
  | 0, .nil, .nil => rfl
  | _ + 1, .cons x xs, .cons y ys => by
    simp only [bvecXor, bvecXor_comm xs ys]
    cases x <;> cases y <;> rfl

theorem bvecXor_zero_left : ∀ {k : Nat} (x : BVec k),
    bvecXor (bvecZero k) x = x
  | 0, .nil => rfl
  | k + 1, .cons x xs => by simp [bvecZero, bvecXor, bvecXor_zero_left xs]

theorem bvecXor_zero_right : ∀ {k : Nat} (x : BVec k),
    bvecXor x (bvecZero k) = x
  | 0, .nil => rfl
  | k + 1, .cons x xs => by simp [bvecZero, bvecXor, bvecXor_zero_right xs]

theorem bvecXor_self : ∀ {k : Nat} (x : BVec k),
    bvecXor x x = bvecZero k
  | 0, .nil => rfl
  | _ + 1, .cons x xs => by simp [bvecZero, bvecXor, bvecXor_self xs]

theorem bvecOddPopcnt_zero : ∀ (k : Nat), bvecOddPopcnt (bvecZero k) = false
  | 0 => rfl
  | k + 1 => by simp [bvecZero, bvecOddPopcnt, bvecOddPopcnt_zero k]

theorem bvecOddPopcnt_unit : ∀ {k : Nat} (i : Fin k), bvecOddPopcnt (bvecUnit i) = true
  | 0, i => Fin.elim0 i
  | k + 1, ⟨0, _⟩ => by simp [bvecUnit, bvecOddPopcnt, bvecOddPopcnt_zero k]
  | _ + 1, ⟨i + 1, hi⟩ => by
    simp [bvecUnit, bvecOddPopcnt, bvecOddPopcnt_unit ⟨i, Nat.lt_of_succ_lt_succ hi⟩]

theorem bvecOddPopcnt_xor : ∀ {k : Nat} (x y : BVec k),
    bvecOddPopcnt (bvecXor x y) = xor (bvecOddPopcnt x) (bvecOddPopcnt y)
  | 0, .nil, .nil => rfl
  | _ + 1, .cons x xs, .cons y ys => by
    simp only [bvecXor, bvecOddPopcnt, bvecOddPopcnt_xor xs ys]
    cases x <;> cases y <;> cases bvecOddPopcnt xs <;> cases bvecOddPopcnt ys <;> rfl

theorem clPosParity_zero_left : ∀ {k : Nat} (y : BVec k), clPosParity (bvecZero k) y = false
  | 0, .nil => rfl
  | k + 1, .cons y ys => by
    simp [bvecZero, clPosParity, bvecOddPopcnt_zero k, clPosParity_zero_left ys]

theorem clPosParity_zero_right : ∀ {k : Nat} (x : BVec k), clPosParity x (bvecZero k) = false
  | 0, .nil => rfl
  | _ + 1, .cons _ xs => by simp [bvecZero, clPosParity, clPosParity_zero_right xs]

theorem clPosParity_cocycle : ∀ {k : Nat} (x y z : BVec k),
    xor (clPosParity x y) (clPosParity (bvecXor x y) z) =
      xor (clPosParity y z) (clPosParity x (bvecXor y z))
  | 0, .nil, .nil, .nil => rfl
  | _ + 1, .cons x xs, .cons y ys, .cons z zs => by
    simp only [bvecXor, clPosParity, bvecOddPopcnt_xor xs ys]
    have ih := clPosParity_cocycle xs ys zs
    revert ih
    generalize clPosParity xs ys = p1
    generalize clPosParity (bvecXor xs ys) zs = p2
    generalize clPosParity ys zs = q1
    generalize clPosParity xs (bvecXor ys zs) = q2
    generalize bvecOddPopcnt xs = ox
    generalize bvecOddPopcnt ys = oy
    intro ih
    cases y <;> cases z <;> cases ox <;> cases oy <;>
      cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;>
      first | rfl | contradiction

theorem clPosParity_units : ∀ {k : Nat} (i j : Fin k),
    clPosParity (bvecUnit i) (bvecUnit j) = decide (j.val < i.val)
  | 0, i, _ => Fin.elim0 i
  | k + 1, ⟨0, _⟩, ⟨0, _⟩ => by
    simp [bvecUnit, clPosParity, bvecOddPopcnt_zero k, clPosParity_zero_left]
  | k + 1, ⟨0, _⟩, ⟨j + 1, _⟩ => by
    simp [bvecUnit, clPosParity, clPosParity_zero_left]
  | k + 1, ⟨i + 1, hi⟩, ⟨0, _⟩ => by
    simp [bvecUnit, clPosParity, bvecOddPopcnt_unit, clPosParity_zero_right]
  | _ + 1, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩ => by
    simp [bvecUnit, clPosParity,
          clPosParity_units ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩]

abbrev ClPosElem (k : Nat) := Bool × BVec k

def clPosMul {k : Nat} (a b : ClPosElem k) : ClPosElem k :=
  (xor (xor a.1 b.1) (clPosParity a.2 b.2), bvecXor a.2 b.2)

def clPosModel (k : Nat) : AnticommutingInvolutions (Fin k) (ClPosElem k) where
  mul := clPosMul
  one := (false, bvecZero k)
  neg x := (!x.1, x.2)
  mul_assoc a b c := by
    rcases a with ⟨sa, x⟩; rcases b with ⟨sb, y⟩; rcases c with ⟨sc, z⟩
    apply Prod.ext
    · dsimp [clPosMul]
      have hc := clPosParity_cocycle x y z
      revert hc
      generalize clPosParity x y = p1
      generalize clPosParity (bvecXor x y) z = p2
      generalize clPosParity y z = q1
      generalize clPosParity x (bvecXor y z) = q2
      intro hc
      cases sa <;> cases sb <;> cases sc <;>
        cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;>
        first | rfl | contradiction
    · exact bvecXor_assoc x y z
  one_mul a := by
    rcases a with ⟨sa, x⟩
    apply Prod.ext
    · simp [clPosMul, clPosParity_zero_left]
    · exact bvecXor_zero_left x
  mul_one a := by
    rcases a with ⟨sa, x⟩
    apply Prod.ext
    · simp [clPosMul, clPosParity_zero_right]
    · exact bvecXor_zero_right x
  neg_neg a := by rcases a with ⟨sa, x⟩; simp
  neg_mul a b := by
    rcases a with ⟨sa, x⟩; rcases b with ⟨sb, y⟩
    apply Prod.ext
    · dsimp [clPosMul]; cases sa <;> cases sb <;> cases clPosParity x y <;> rfl
    · rfl
  mul_neg a b := by
    rcases a with ⟨sa, x⟩; rcases b with ⟨sb, y⟩
    apply Prod.ext
    · dsimp [clPosMul]; cases sa <;> cases sb <;> cases clPosParity x y <;> rfl
    · rfl
  R i := (false, bvecUnit i)
  involution i := by
    apply Prod.ext
    · simp [clPosMul, clPosParity_units]
    · exact bvecXor_self (bvecUnit i)
  anticommute_distinct {i j} hij := by
    apply Prod.ext
    · dsimp [clPosMul]
      rw [clPosParity_units i j, clPosParity_units j i]
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      by_cases hlt : j.val < i.val
      · have hgt : ¬ (i.val < j.val) := by omega
        simp [hlt, hgt]
      · have hgt : i.val < j.val := by omega
        simp [hlt, hgt]
    · exact bvecXor_comm (bvecUnit i) (bvecUnit j)

theorem clPosModel_nondegenerate (k : Nat) (x : ClPosElem k) :
    (clPosModel k).neg x ≠ x := by
  rcases x with ⟨s, v⟩
  intro h
  have hs := congrArg Prod.fst h
  cases s <;> simp [clPosModel] at hs

-- ============================================================================
-- 2. Universal Bit-Tape Width `W ∈ ℕ`, `K`-Input `XOR`, and Gram Rank `2^k - 1`
-- ============================================================================

def count01 : List Bool → List Bool → Int
  | x :: xs, y :: ys => (if (!x && y) then 1 else 0) + count01 xs ys
  | _, _ => 0

def count10 : List Bool → List Bool → Int
  | x :: xs, y :: ys => (if (x && !y) then 1 else 0) + count10 xs ys
  | _, _ => 0

def count11 : List Bool → List Bool → Int
  | x :: xs, y :: ys => (if (x && y) then 1 else 0) + count11 xs ys
  | _, _ => 0

def zeroTape (W : Nat) : List Bool := List.replicate W false

def hammingInt : List Bool → List Bool → Int
  | x :: xs, y :: ys => (if xor x y then 1 else 0) + hammingInt xs ys
  | _, _ => 0

theorem hammingInt_eq_popcntBits : ∀ (xs ys : List Bool),
    hammingInt xs ys = (popcntBits (xorBits xs ys) : Int)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [hammingInt, xorBits, popcntBits, hammingInt_eq_popcntBits xs ys]
    cases x <;> cases y <;> dsimp <;> omega

theorem hamming_xor_closure_distances : ∀ (u v : List Bool),
    u.length = v.length →
    let z := zeroTape u.length
    let w := xorBits u v
    let a := count01 u v
    let b := count10 u v
    let c := count11 u v
    hammingInt z u = b + c ∧
    hammingInt z v = a + c ∧
    hammingInt z w = a + b ∧
    hammingInt u v = a + b ∧
    hammingInt u w = a + c ∧
    hammingInt v w = b + c
  | [], [], _ => by simp [zeroTape, xorBits, count01, count10, count11, hammingInt]
  | x :: xs, y :: ys, hlen => by
    have ih := hamming_xor_closure_distances xs ys (Nat.succ.inj hlen)
    rcases ih with ⟨hzu, hzv, hzw, huv, huw, hvw⟩
    dsimp only [zeroTape] at *
    simp only [List.length_cons, List.replicate_succ, xorBits, count01, count10, count11,
               hammingInt] at *
    cases x <;> cases y <;> dsimp at * <;> omega

theorem tape_cayley_menger_eq_32_abc_all_widths (u v : List Bool) (hlen : u.length = v.length) :
    let z := zeroTape u.length
    let w := xorBits u v
    cayleyMenger4
      (hammingInt z u) (hammingInt z v) (hammingInt z w)
      (hammingInt u v) (hammingInt u w) (hammingInt v w) =
      32 * count01 u v * count10 u v * count11 u v := by
  rcases hamming_xor_closure_distances u v hlen with ⟨h1, h2, h3, h4, h5, h6⟩
  dsimp only
  rw [h1, h2, h3, h4, h5, h6]
  exact xor_cayley_menger_eq_32_abc (count01 u v) (count10 u v) (count11 u v)

theorem t2_spin_solves_arbitrary_k_xor (xs : List Bool) :
    ((xs.foldl (fun ph b => (ph + if b then 1 else 0) % 2) 0) == 1) =
      xs.foldl xor false := by
  have gen : ∀ (ys : List Bool) (ph : Nat), ph < 2 →
      ((ys.foldl (fun p b => (p + if b then 1 else 0) % 2) ph) == 1) =
        ys.foldl xor (ph == 1) := by
    intro ys
    induction ys with
    | nil => intro ph _; rfl
    | cons b rest ih =>
      intro ph hph
      simp only [List.foldl_cons]
      have hnext : (ph + if b then 1 else 0) % 2 < 2 := by omega
      rw [ih _ hnext]
      congr 1
      have hcases : ph = 0 ∨ ph = 1 := by omega
      rcases hcases with rfl | rfl <;> cases b <;> rfl
  exact gen xs 0 (by omega)

def walshTape : List Bool → List Bool
  | [] => [false]
  | false :: ms => walshTape ms ++ walshTape ms
  | true :: ms => walshTape ms ++ (walshTape ms).map not

theorem walshTape_length : ∀ (ms : List Bool),
    (walshTape ms).length = 2 ^ ms.length
  | [] => rfl
  | false :: ms => by
    simp only [walshTape, List.length_append, List.length_cons, walshTape_length ms, Nat.pow_succ]
    omega
  | true :: ms => by
    simp only [walshTape, List.length_append, List.length_map, List.length_cons,
               walshTape_length ms, Nat.pow_succ]
    omega

theorem popcntBits_append : ∀ (xs ys : List Bool),
    popcntBits (xs ++ ys) = popcntBits xs + popcntBits ys
  | [], ys => by simp [popcntBits]
  | b :: xs, ys => by
    simp only [List.cons_append, popcntBits, popcntBits_append xs ys]
    omega

theorem popcntBits_add_map_not : ∀ (xs : List Bool),
    popcntBits xs + popcntBits (xs.map not) = xs.length
  | [] => rfl
  | b :: bs => by
    have ih := popcntBits_add_map_not bs
    cases b <;> simp [popcntBits] <;> omega

theorem xorBits_append : ∀ (x1 x2 y1 y2 : List Bool),
    x1.length = y1.length →
    xorBits (x1 ++ x2) (y1 ++ y2) = xorBits x1 y1 ++ xorBits x2 y2
  | [], x2, [], y2, _ => rfl
  | a :: x1, x2, b :: y1, y2, h => by
    simp [xorBits, xorBits_append x1 x2 y1 y2 (Nat.succ.inj h)]

theorem xorBits_map_not_right : ∀ (xs ys : List Bool),
    xorBits xs (ys.map not) = (xorBits xs ys).map not
  | [], _ => rfl
  | _, [] => by simp [xorBits]
  | x :: xs, y :: ys => by
    simp only [List.map_cons, xorBits, xorBits_map_not_right xs ys]
    cases x <;> cases y <;> rfl

theorem xorBits_map_not_left : ∀ (xs ys : List Bool),
    xorBits (xs.map not) ys = (xorBits xs ys).map not
  | [], _ => rfl
  | _, [] => by simp [xorBits]
  | x :: xs, y :: ys => by
    simp only [List.map_cons, xorBits, xorBits_map_not_left xs ys]
    cases x <;> cases y <;> rfl

theorem xorBits_map_not_both : ∀ (xs ys : List Bool),
    xorBits (xs.map not) (ys.map not) = xorBits xs ys
  | [], _ => rfl
  | _, [] => by simp [xorBits]
  | x :: xs, y :: ys => by
    simp only [List.map_cons, xorBits, xorBits_map_not_both xs ys]
    cases x <;> cases y <;> rfl

theorem walshTape_xor : ∀ (m1 m2 : List Bool),
    m1.length = m2.length →
    walshTape (xorBits m1 m2) = xorBits (walshTape m1) (walshTape m2)
  | [], [], _ => rfl
  | b1 :: m1, b2 :: m2, hlen => by
    have htail : m1.length = m2.length := Nat.succ.inj hlen
    have ih := walshTape_xor m1 m2 htail
    have hlenW : (walshTape m1).length = (walshTape m2).length := by
      rw [walshTape_length, walshTape_length, htail]
    cases b1 <;> cases b2
    · simp [xorBits, walshTape, ih, xorBits_append _ _ _ _ hlenW]
    · simp [xorBits, walshTape, ih, xorBits_append _ _ _ _ hlenW, xorBits_map_not_right]
    · simp [xorBits, walshTape, ih, xorBits_append _ _ _ _ hlenW, xorBits_map_not_left]
    · simp [xorBits, walshTape, ih, xorBits_append _ _ _ _ hlenW, xorBits_map_not_both]

theorem walshTape_weight_half : ∀ (ms : List Bool),
    ms.any id = true →
    popcntBits (walshTape ms) = 2 ^ (ms.length - 1)
  | [], h => by simp at h
  | true :: ms, _ => by
    simp only [walshTape, popcntBits_append, List.length_cons, Nat.add_sub_cancel]
    rw [popcntBits_add_map_not, walshTape_length]
  | false :: ms, h => by
    have hms : ms.any id = true := by simpa using h
    have hne : 1 ≤ ms.length := by
      cases ms with
      | nil => simp at hms
      | cons _ _ => simp
    simp only [walshTape, popcntBits_append, List.length_cons, Nat.add_sub_cancel]
    rw [walshTape_weight_half ms hms]
    have hp : ms.length = (ms.length - 1) + 1 := by omega
    conv => rhs; rw [hp, Nat.pow_succ]
    omega

def sumFin : {N : Nat} → (Fin N → Int) → Int
  | 0, _ => 0
  | N + 1, v => v ⟨0, Nat.zero_lt_succ N⟩ + sumFin (fun i : Fin N => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem sumFin_const : ∀ (N : Nat) (c : Int),
    sumFin (fun (_ : Fin N) => c) = (N : Int) * c
  | 0, _ => by simp [sumFin]
  | N + 1, c => by
    simp only [sumFin, sumFin_const N c]
    grind

theorem sumFin_add : ∀ {N : Nat} (u w : Fin N → Int),
    sumFin (fun i => u i + w i) = sumFin u + sumFin w
  | 0, _, _ => by simp [sumFin]
  | N + 1, u, w => by
    simp only [sumFin, sumFin_add]
    omega

theorem sumFin_eq_zero : ∀ {N : Nat} (u : Fin N → Int),
    (∀ i : Fin N, u i = 0) → sumFin u = 0
  | 0, _, _ => rfl
  | N + 1, u, h => by
    simp only [sumFin, h ⟨0, Nat.zero_lt_succ N⟩]
    rw [sumFin_eq_zero _ (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]
    omega

theorem simplex_gram_kernel_trivial (N : Nat) (v : Fin N → Int)
    (hKer : ∀ i : Fin N, v i + sumFin v = 0) :
    ∀ i : Fin N, v i = 0 := by
  have hSumZero : sumFin (fun i => v i + sumFin v) = 0 := sumFin_eq_zero _ hKer
  rw [sumFin_add, sumFin_const] at hSumZero
  have hFactor : ((N : Int) + 1) * sumFin v = 0 := by grind
  have hPos : (N : Int) + 1 ≠ 0 := by omega
  have hS : sumFin v = 0 := by
    rcases Int.mul_eq_zero.mp hFactor with h1 | h2
    · exact False.elim (hPos h1)
    · exact h2
  intro i
  have hi := hKer i
  omega

theorem sumFin_mul_const_left : ∀ {N : Nat} (c : Int) (u : Fin N → Int),
    sumFin (fun i => c * u i) = c * sumFin u
  | 0, _, _ => by simp [sumFin]
  | N + 1, c, u => by
    simp only [sumFin, sumFin_mul_const_left c
      (fun i : Fin N => u ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]
    grind

theorem sumFin_point_mass : ∀ {N : Nat} (idx : Fin N) (val : Fin N → Int),
    sumFin (fun k : Fin N => if k = idx then val k else 0) = val idx
  | 0, idx, _ => Fin.elim0 idx
  | N + 1, ⟨0, h0⟩, val => by
    simp only [sumFin]
    have hrest : sumFin (fun i : Fin N =>
        if (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (N + 1)) = ⟨0, h0⟩ then
          val ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
        else 0) = 0 := by
      apply sumFin_eq_zero
      intro i
      simp
    simp only [↓reduceIte, hrest]
    omega
  | N + 1, ⟨m + 1, hm⟩, val => by
    simp only [sumFin]
    have h0ne : (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)) ≠ ⟨m + 1, hm⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    simp only [h0ne, ↓reduceIte]
    have htail : (fun i : Fin N =>
        if (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (N + 1)) = ⟨m + 1, hm⟩ then
          val ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
        else 0) =
        (fun i : Fin N =>
          if i = ⟨m, Nat.lt_of_succ_lt_succ hm⟩ then
            val ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
          else 0) := by
      funext i
      by_cases hi : i.val = m
      · have e2 : i = ⟨m, Nat.lt_of_succ_lt_succ hm⟩ := Fin.ext hi
        simp [e2]
      · have e1 : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (N + 1)) ≠ ⟨m + 1, hm⟩ :=
          fun h => hi (by have hv := congrArg Fin.val h; dsimp at hv; omega)
        have e2 : i ≠ ⟨m, Nat.lt_of_succ_lt_succ hm⟩ :=
          fun h => hi (congrArg Fin.val h)
        simp [e1, e2]
    rw [htail, sumFin_point_mass ⟨m, Nat.lt_of_succ_lt_succ hm⟩
        (fun i => val ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]
    have heq_idx : (⟨(⟨m, Nat.lt_of_succ_lt_succ hm⟩ : Fin N).val + 1,
        Nat.succ_lt_succ (⟨m, Nat.lt_of_succ_lt_succ hm⟩ : Fin N).isLt⟩ : Fin (N + 1)) =
        ⟨m + 1, hm⟩ := Fin.ext rfl
    rw [heq_idx]
    omega

theorem zeroTape_add : ∀ (a b : Nat), zeroTape (a + b) = zeroTape a ++ zeroTape b
  | 0, _ => by simp [zeroTape]
  | a + 1, b => by
    have ih := zeroTape_add a b
    have h1 : zeroTape (a + 1 + b) = false :: zeroTape (a + b) := by
      dsimp [zeroTape]; rw [Nat.succ_add]; rfl
    have h2 : zeroTape (a + 1) = false :: zeroTape a := rfl
    rw [h1, h2, List.cons_append, ih]

theorem walshTape_zero : ∀ (k : Nat), walshTape (zeroTape k) = zeroTape (2 ^ k)
  | 0 => rfl
  | k + 1 => by
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have hz : zeroTape (k + 1) = false :: zeroTape k := rfl
    rw [hz, walshTape, walshTape_zero k, hpow, zeroTape_add]

theorem popcntBits_zeroTape : ∀ (n : Nat), popcntBits (zeroTape n) = 0
  | 0 => rfl
  | n + 1 => by
    have hz : zeroTape (n + 1) = false :: zeroTape n := rfl
    rw [hz, popcntBits, popcntBits_zeroTape n]
    rfl

theorem hammingInt_zeroTape_left (xs : List Bool) :
    hammingInt (zeroTape xs.length) xs = (popcntBits xs : Int) := by
  rw [hammingInt_eq_popcntBits]
  dsimp [zeroTape]
  rw [xorBits_false_left]

theorem xorBits_any_false_eq : ∀ (xs ys : List Bool),
    xs.length = ys.length → (xorBits xs ys).any id = false → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, hany => by
    simp only [xorBits, List.any_cons, id_eq, Bool.or_eq_false_iff] at hany
    have hxy : x = y := by
      cases x <;> cases y <;> simp at hany ⊢
    rw [hxy, xorBits_any_false_eq xs ys (Nat.succ.inj hlen) hany.2]

/-- Exact origin-anchored doubled Hamming Gram entry on non-zero `k`-bit Walsh rhythms:
    `d(0, W_x) + d(0, W_y) - d(W_x, W_y) = 2^{k-1} * (1 + δ_{x,y})`. -/
theorem walsh_doubled_gram_entry (x y : List Bool)
    (hlen : x.length = y.length) (hx : x.any id = true) (hy : y.any id = true) :
    let z := zeroTape (2 ^ x.length)
    hammingInt z (walshTape x) + hammingInt z (walshTape y) -
      hammingInt (walshTape x) (walshTape y) =
      if x = y then 2 * ((2 ^ (x.length - 1) : Nat) : Int)
      else ((2 ^ (x.length - 1) : Nat) : Int) := by
  dsimp only
  have hzx : hammingInt (zeroTape (2 ^ x.length)) (walshTape x) =
      ((2 ^ (x.length - 1) : Nat) : Int) := by
    rw [← walshTape_length x, hammingInt_zeroTape_left, walshTape_weight_half x hx]
  have hzy : hammingInt (zeroTape (2 ^ x.length)) (walshTape y) =
      ((2 ^ (x.length - 1) : Nat) : Int) := by
    rw [hlen, ← walshTape_length y, hammingInt_zeroTape_left, walshTape_weight_half y hy, ← hlen]
  rw [hzx, hzy, hammingInt_eq_popcntBits, ← walshTape_xor x y hlen]
  by_cases hxy : x = y
  · subst y
    simp only [↓reduceIte, xorBits_self]
    have hz : List.replicate x.length false = zeroTape x.length := rfl
    rw [hz, walshTape_zero, popcntBits_zeroTape]
    omega
  · simp only [hxy, ↓reduceIte]
    have hany_xy : (xorBits x y).any id = true := by
      cases h : (xorBits x y).any id with
      | true => rfl
      | false => exact False.elim (hxy (xorBits_any_false_eq x y hlen h))
    rw [walshTape_weight_half (xorBits x y) hany_xy, xorBits_length x y hlen]
    omega

def natToMask : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, m => decide (m % 2 = 1) :: natToMask k (m / 2)

def maskToNat : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * maskToNat bs

theorem natToMask_length : ∀ (k m : Nat), (natToMask k m).length = k
  | 0, _ => rfl
  | k + 1, m => by simp [natToMask, natToMask_length k (m / 2)]

theorem maskToNat_natToMask : ∀ (k m : Nat), m < 2 ^ k → maskToNat (natToMask k m) = m
  | 0, m, hm => by simp [natToMask, maskToNat]; omega
  | k + 1, m, hm => by
    have hm2 : m / 2 < 2 ^ k := by rw [Nat.pow_succ] at hm; omega
    simp only [natToMask, maskToNat, maskToNat_natToMask k (m / 2) hm2]
    by_cases hodd : m % 2 = 1
    · simp [hodd]; omega
    · simp [hodd]; omega

theorem maskToNat_eq_zero_of_any_false : ∀ (xs : List Bool),
    xs.any id = false → maskToNat xs = 0
  | [], _ => rfl
  | b :: bs, h => by
    cases b with
    | true => simp at h
    | false =>
      have hbs : bs.any id = false := by simpa using h
      simp [maskToNat, maskToNat_eq_zero_of_any_false bs hbs]

def nonzeroMask (k : Nat) (i : Fin (2 ^ k - 1)) : List Bool :=
  natToMask k (i.val + 1)

theorem nonzeroMask_any_true (k : Nat) (i : Fin (2 ^ k - 1)) :
    (nonzeroMask k i).any id = true := by
  have hi_lt : i.val + 1 < 2 ^ k := by
    have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hlt := i.isLt
    omega
  cases hany : (nonzeroMask k i).any id with
  | true => rfl
  | false =>
    have hz := maskToNat_eq_zero_of_any_false (nonzeroMask k i) hany
    have hm := maskToNat_natToMask k (i.val + 1) hi_lt
    dsimp [nonzeroMask] at hz
    omega

theorem nonzeroMask_eq_iff (k : Nat) (i j : Fin (2 ^ k - 1)) :
    nonzeroMask k i = nonzeroMask k j ↔ i = j := by
  constructor
  · intro heq
    have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hi_lt : i.val + 1 < 2 ^ k := by have h := i.isLt; omega
    have hj_lt : j.val + 1 < 2 ^ k := by have h := j.isLt; omega
    have hm := congrArg maskToNat heq
    dsimp [nonzeroMask] at hm
    rw [maskToNat_natToMask k (i.val + 1) hi_lt, maskToNat_natToMask k (j.val + 1) hj_lt] at hm
    exact Fin.ext (by omega)
  · intro hij; subst j; rfl

def walshGramMatrix (k : Nat) (i j : Fin (2 ^ k - 1)) : Int :=
  let z := zeroTape (2 ^ k)
  let wi := walshTape (nonzeroMask k i)
  let wj := walshTape (nonzeroMask k j)
  hammingInt z wi + hammingInt z wj - hammingInt wi wj

theorem walshGramMatrix_entry (k : Nat) (i j : Fin (2 ^ k - 1)) :
    walshGramMatrix k i j =
      ((2 ^ (k - 1) : Nat) : Int) * (if j = i then 2 else 1) := by
  dsimp [walshGramMatrix]
  have hlen_i : (nonzeroMask k i).length = k := natToMask_length k (i.val + 1)
  have hlen_j : (nonzeroMask k j).length = k := natToMask_length k (j.val + 1)
  have hlen : (nonzeroMask k i).length = (nonzeroMask k j).length := by omega
  have hEntry := walsh_doubled_gram_entry (nonzeroMask k i) (nonzeroMask k j)
    hlen (nonzeroMask_any_true k i) (nonzeroMask_any_true k j)
  dsimp only at hEntry
  rw [hlen_i] at hEntry
  rw [hEntry]
  by_cases hij : j = i
  · subst j; simp; omega
  · have hne : nonzeroMask k i ≠ nonzeroMask k j :=
      fun heq => hij ((nonzeroMask_eq_iff k i j).mp heq).symm
    simp [hij, hne]

theorem int_pow2_pos (n : Nat) : 0 < ((2 ^ n : Nat) : Int) := by
  have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  omega

/-- Full integer rank (`ker = {0}`, rank `2^k - 1`) of the concrete origin-anchored Hamming
    Gram matrix `walshGramMatrix k` across all `2^k - 1` non-zero `k`-bit Walsh rhythms (`∀ k ∈ ℕ`). -/
theorem walsh_closure_gram_full_rank_all_k (k : Nat) (v : Fin (2 ^ k - 1) → Int)
    (hKer : ∀ i : Fin (2 ^ k - 1), sumFin (fun j => walshGramMatrix k i j * v j) = 0) :
    ∀ i : Fin (2 ^ k - 1), v i = 0 := by
  apply simplex_gram_kernel_trivial (2 ^ k - 1) v
  intro i
  have hi := hKer i
  have hfn : (fun j : Fin (2 ^ k - 1) => walshGramMatrix k i j * v j) =
      (fun j : Fin (2 ^ k - 1) =>
        ((2 ^ (k - 1) : Nat) : Int) * ((if j = i then v j else 0) + v j)) := by
    funext j
    rw [walshGramMatrix_entry]
    by_cases hji : j = i <;> simp [hji] <;> grind
  rw [hfn, sumFin_mul_const_left, sumFin_add, sumFin_point_mass] at hi
  have hpos := int_pow2_pos (k - 1)
  rcases Int.mul_eq_zero.mp hi with h1 | h2
  · omega
  · exact h2

-- ============================================================================
-- 3. Universal Step-by-Step Spinor Teleport, Sierpinski Hole Exclusion, & Hanoi
-- ============================================================================

def spinorStep (p q : Nat) (st : Nat × Bool) : Nat × Bool :=
  let s := st.1 + p
  (s % q, xor st.2 (decide ((s / q) % 2 = 1)))

def spinorIter (p q : Nat) : Nat → Nat × Bool
  | 0 => (0, false)
  | n + 1 => spinorStep p q (spinorIter p q n)

theorem spinorIter_div_mod (n p q : Nat) (hq : 0 < q) :
    spinorIter p q n = ((n * p) % q, decide (((n * p) / q) % 2 = 1)) := by
  induction n with
  | zero => simp [spinorIter]
  | succ n ih =>
    simp only [spinorIter, ih, spinorStep]
    let S := n * p
    have hS : S = q * (S / q) + S % q := (Nat.div_add_mod S q).symm
    let Q := S / q
    let R := S % q
    let dQ := (R + p) / q
    let nR := (R + p) % q
    have hnR_lt : nR < q := Nat.mod_lt (R + p) hq
    have hRp : R + p = q * dQ + nR := (Nat.div_add_mod (R + p) q).symm
    have hNext : (n + 1) * p = q * (Q + dQ) + nR := by
      have hm : (n + 1) * p = S + p := by dsimp [S]; grind
      dsimp [S, Q, R, dQ, nR] at *
      grind
    have hModEq : ((n + 1) * p) % q = nR := by
      have hcomm : q * (Q + dQ) + nR = nR + (Q + dQ) * q := by grind
      rw [hNext, hcomm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hnR_lt]
    have hDivEq : ((n + 1) * p) / q = Q + dQ := by
      have hdm := (Nat.div_add_mod ((n + 1) * p) q).symm
      rw [hModEq] at hdm
      have heq : q * (((n + 1) * p) / q) = q * (Q + dQ) := by omega
      exact Nat.eq_of_mul_eq_mul_left hq heq
    apply Prod.ext
    · exact hModEq.symm
    · rw [hDivEq]
      dsimp [Q, dQ, R, S]
      by_cases hQ : (n * p / q) % 2 = 1 <;> by_cases hdQ : ((n * p % q + p) / q) % 2 = 1
      · have hsum : (n * p / q + (n * p % q + p) / q) % 2 ≠ 1 := by omega
        simp [hQ, hdQ, hsum]
      · have hsum : (n * p / q + (n * p % q + p) / q) % 2 = 1 := by omega
        simp [hQ, hdQ, hsum]
      · have hsum : (n * p / q + (n * p % q + p) / q) % 2 = 1 := by omega
        simp [hQ, hdQ, hsum]
      · have hsum : (n * p / q + (n * p % q + p) / q) % 2 ≠ 1 := by omega
        simp [hQ, hdQ, hsum]

theorem spinor_step_iter_eq_double_mod (n p q : Nat) (hq : 0 < q) :
    let r := (n * p) % (2 * q)
    spinorIter p q n = (r % q, decide (q ≤ r)) := by
  rw [spinorIter_div_mod n p q hq]
  let S := n * p
  have h2q : 0 < 2 * q := by omega
  let K := S / (2 * q)
  let r := S % (2 * q)
  have hr_lt : r < 2 * q := Nat.mod_lt S h2q
  have hS : S = 2 * q * K + r := (Nat.div_add_mod S (2 * q)).symm
  dsimp only
  change (S % q, decide ((S / q) % 2 = 1)) = (r % q, decide (q ≤ r))
  apply Prod.ext
  · have hmul : 2 * q * K + r = r + (2 * K) * q := by grind
    rw [hS, hmul, Nat.add_mul_mod_self_right]
  · by_cases hge : q ≤ r
    · let r' := r - q
      have hr'_lt : r' < q := by omega
      have hS2 : S = q * (2 * K + 1) + r' := by dsimp [r']; grind
      have hMod : S % q = r' := by
        have hc : q * (2 * K + 1) + r' = r' + (2 * K + 1) * q := by grind
        rw [hS2, hc, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr'_lt]
      have hDiv : S / q = 2 * K + 1 := by
        have hdm := (Nat.div_add_mod S q).symm
        rw [hMod] at hdm
        have heq : q * (S / q) = q * (2 * K + 1) := by omega
        exact Nat.eq_of_mul_eq_mul_left hq heq
      have hodd : (2 * K + 1) % 2 = 1 := by omega
      simp [hge, hDiv, hodd]
    · have hr_lt_q : r < q := by omega
      have hS2 : S = q * (2 * K) + r := by grind
      have hMod : S % q = r := by
        have hc : q * (2 * K) + r = r + (2 * K) * q := by grind
        rw [hS2, hc, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt_q]
      have hDiv : S / q = 2 * K := by
        have hdm := (Nat.div_add_mod S q).symm
        rw [hMod] at hdm
        have heq : q * (S / q) = q * (2 * K) := by omega
        exact Nat.eq_of_mul_eq_mul_left hq heq
      have heven : (2 * K) % 2 ≠ 1 := by omega
      simp [hge, hDiv]

def baryWeight (v : Fin 3) : List (Fin 3) → Nat
  | [] => 0
  | c :: cs => (if c = v then 1 else 0) + 2 * baryWeight v cs

theorem baryWeight_sum_all (cs : List (Fin 3)) :
    baryWeight 0 cs + baryWeight 1 cs + baryWeight 2 cs =
      2 ^ cs.length - 1 := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [baryWeight, List.length_cons, Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ rest.length := Nat.one_le_two_pow
    have hcases : c = 0 ∨ c = 1 ∨ c = 2 := by
      rcases c with ⟨val, hlt⟩
      have hv : val = 0 ∨ val = 1 ∨ val = 2 := by omega
      rcases hv with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rcases hcases with rfl | rfl | rfl
    · have d1 : (if (0 : Fin 3) = 0 then 1 else 0) = 1 := by decide
      have d2 : (if (0 : Fin 3) = 1 then 1 else 0) = 0 := by decide
      have d3 : (if (0 : Fin 3) = 2 then 1 else 0) = 0 := by decide
      rw [d1, d2, d3]; omega
    · have d1 : (if (1 : Fin 3) = 0 then 1 else 0) = 0 := by decide
      have d2 : (if (1 : Fin 3) = 1 then 1 else 0) = 1 := by decide
      have d3 : (if (1 : Fin 3) = 2 then 1 else 0) = 0 := by decide
      rw [d1, d2, d3]; omega
    · have d1 : (if (2 : Fin 3) = 0 then 1 else 0) = 0 := by decide
      have d2 : (if (2 : Fin 3) = 1 then 1 else 0) = 0 := by decide
      have d3 : (if (2 : Fin 3) = 2 then 1 else 0) = 1 := by decide
      rw [d1, d2, d3]; omega

theorem baryWeight_last_ge_top_octave : ∀ (cs : List (Fin 3)) (hne : cs ≠ []),
    2 ^ (cs.length - 1) ≤ baryWeight (cs.getLast hne) cs
  | [], hne => False.elim (hne rfl)
  | [c], _ => by simp [baryWeight]
  | c :: c' :: rest, _ => by
    have hne' : c' :: rest ≠ [] := List.cons_ne_nil c' rest
    have ih := baryWeight_last_ge_top_octave (c' :: rest) hne'
    have hlast : (c :: c' :: rest).getLast (List.cons_ne_nil _ _) = (c' :: rest).getLast hne' :=
      List.getLast_cons hne'
    rw [hlast, baryWeight]
    have hlen_eq : (c :: c' :: rest).length - 1 = (c' :: rest).length := rfl
    rw [hlen_eq]
    have hp : (c' :: rest).length = ((c' :: rest).length - 1) + 1 := by simp
    have hpow : 2 ^ (c' :: rest).length = 2 * 2 ^ ((c' :: rest).length - 1) := by
      conv => lhs; rw [hp, Nat.pow_succ]
      omega
    omega

theorem sierpinski_excludes_central_hole_all_n (cs : List (Fin 3)) (hne : cs ≠ []) :
    baryWeight 0 cs + baryWeight 1 cs + baryWeight 2 cs <
      2 * baryWeight (cs.getLast hne) cs := by
  rw [baryWeight_sum_all]
  have htop := baryWeight_last_ge_top_octave cs hne
  have hlen : 1 ≤ cs.length := by
    cases cs with
    | nil => exact False.elim (hne rfl)
    | cons _ _ => simp
  have hp : cs.length = (cs.length - 1) + 1 := by omega
  have hpow : 2 ^ cs.length = 2 * 2 ^ (cs.length - 1) := by
    conv => lhs; rw [hp, Nat.pow_succ]
    omega
  have hpos : 1 ≤ 2 ^ cs.length := Nat.one_le_two_pow
  omega

def negSpinMod3 (s : Nat) : Nat := (3 - s % 3) % 3

def hanoiMoves : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n + 1, spin =>
    let childSpin := negSpinMod3 spin
    hanoiMoves n childSpin ++ [(n, spin % 3)] ++ hanoiMoves n childSpin

theorem hanoiMoves_length : ∀ (n spin : Nat),
    (hanoiMoves n spin).length = 2 ^ n - 1
  | 0, _ => rfl
  | n + 1, spin => by
    simp only [hanoiMoves, List.length_append, List.length_singleton,
               hanoiMoves_length n (negSpinMod3 spin), Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

def execHanoi : List (Nat × Nat) → (Nat → Nat) → Option (Nat → Nat)
  | [], pos => some pos
  | (k, spin) :: rest, pos =>
    let src := pos k
    let dst := (src + spin) % 3
    let legal := (List.range k).all fun j => decide (pos j ≠ src ∧ pos j ≠ dst)
    if legal then
      execHanoi rest (fun m => if m = k then dst else pos m)
    else
      none

theorem execHanoi_append : ∀ (xs ys : List (Nat × Nat)) (pos : Nat → Nat),
    execHanoi (xs ++ ys) pos =
      match execHanoi xs pos with
      | none => none
      | some mid => execHanoi ys mid
  | [], ys, pos => rfl
  | (k, spin) :: xs, ys, pos => by
    simp only [List.cons_append, execHanoi]
    split
    · exact execHanoi_append xs ys _
    · rfl

theorem hanoi_top_down_legal_and_reaches_target_all_n :
    ∀ (n : Nat) (s : Nat) (src : Nat) (pos : Nat → Nat),
      (s = 1 ∨ s = 2) →
      src < 3 →
      (∀ j, j < n → pos j = src) →
      ∃ pos',
        execHanoi (hanoiMoves n s) pos = some pos' ∧
        (∀ j, j < n → pos' j = (src + s) % 3) ∧
        (∀ j, n ≤ j → pos' j = pos j)
  | 0, _, _, pos, _, _, _ => by
    refine ⟨pos, rfl, ?_, ?_⟩
    · intro j hj; omega
    · intro j _; rfl
  | n + 1, s, src, pos, hs, hsrc, hlow => by
    let cs := negSpinMod3 s
    have hcs : cs = 1 ∨ cs = 2 := by
      dsimp [cs, negSpinMod3]; rcases hs with rfl | rfl <;> decide
    have hlow_n : ∀ j, j < n → pos j = src := fun j hj => hlow j (by omega)
    rcases hanoi_top_down_legal_and_reaches_target_all_n n cs src pos hcs hsrc hlow_n with
      ⟨pos1, hex1, hpos1_low, hpos1_hi⟩
    let mid := (src + cs) % 3
    let dst := (src + s) % 3
    have hpos1_n : pos1 n = src := by
      rw [hpos1_hi n (by omega), hlow n (by omega)]
    have hmid_ne_src : mid ≠ src := by
      dsimp [mid, cs, negSpinMod3]; rcases hs with rfl | rfl <;> omega
    have hmid_ne_dst : mid ≠ dst := by
      dsimp [mid, dst, cs, negSpinMod3]; rcases hs with rfl | rfl <;> omega
    have hlegal_n : ((List.range n).all fun j =>
        decide (pos1 j ≠ pos1 n ∧ pos1 j ≠ (pos1 n + s % 3) % 3)) = true := by
      rw [List.all_eq_true]
      intro j hj
      have hj_lt : j < n := List.mem_range.mp hj
      have hpj : pos1 j = mid := hpos1_low j hj_lt
      have hs_mod : s % 3 = s := by rcases hs with rfl | rfl <;> rfl
      rw [hpj, hpos1_n, hs_mod]
      exact decide_eq_true ⟨hmid_ne_src, hmid_ne_dst⟩
    let pos2 : Nat → Nat := fun m => if m = n then (pos1 n + s % 3) % 3 else pos1 m
    have hpos2_n : pos2 n = dst := by
      have hs_mod : s % 3 = s := by rcases hs with rfl | rfl <;> rfl
      simp [pos2, dst, hpos1_n, hs_mod]
    have hpos2_low : ∀ j, j < n → pos2 j = mid := by
      intro j hj
      have hne : j ≠ n := by omega
      dsimp [pos2, mid]
      simp [hne, hpos1_low j hj]
    have hmid_lt : mid < 3 := by dsimp [mid]; omega
    rcases hanoi_top_down_legal_and_reaches_target_all_n n cs mid pos2 hcs hmid_lt hpos2_low with
      ⟨pos3, hex3, hpos3_low, hpos3_hi⟩
    have hmid_plus_cs : (mid + cs) % 3 = dst := by
      dsimp [mid, dst, cs, negSpinMod3]; rcases hs with rfl | rfl <;> omega
    refine ⟨pos3, ?_, ?_, ?_⟩
    · simp only [hanoiMoves, List.append_assoc, execHanoi_append]
      dsimp [cs] at hex1 hex3
      rw [hex1]
      simp only [execHanoi, hlegal_n, ↓reduceIte]
      exact hex3
    · intro j hj
      by_cases hjn : j < n
      · rw [hpos3_low j hjn, hmid_plus_cs]
      · have hjeq : j = n := by omega
        subst j
        rw [hpos3_hi n (by omega), hpos2_n]
    · intro j hj
      have hgt : j ≠ n := by omega
      rw [hpos3_hi j (by omega)]
      simp [pos2, hgt, hpos1_hi j (by omega)]

def listGetOpt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, i + 1 => listGetOpt xs i

theorem listGetOpt_eq_getElemOpt {α : Type} : ∀ (xs : List α) (i : Nat),
    listGetOpt xs i = xs[i]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => listGetOpt_eq_getElemOpt xs i

theorem listGetOpt_append {α : Type} : ∀ (xs ys : List α) (i : Nat),
    listGetOpt (xs ++ ys) i =
      if i < xs.length then listGetOpt xs i else listGetOpt ys (i - xs.length)
  | [], _, _ => by simp
  | _ :: _, _, 0 => by simp [listGetOpt]
  | _ :: xs, ys, i + 1 => by
    simp only [List.cons_append, listGetOpt, List.length_cons, listGetOpt_append xs ys i]
    by_cases h : i < xs.length
    · have h1 : i + 1 < xs.length + 1 := by omega
      simp [h, h1]
    · have h1 : ¬ (i + 1 < xs.length + 1) := by omega
      have hsub : i + 1 - (xs.length + 1) = i - xs.length := by omega
      simp [h, h1, hsub]

theorem ctzNat_lt : ∀ (n t : Nat), 1 ≤ t → t < 2 ^ n → ctzNat n t < n
  | 0, _, h1, hlt => by simp at hlt; omega
  | n + 1, t, h1, hlt => by
    change (if t % 2 == 1 then 0 else 1 + ctzNat n (t / 2)) < n + 1
    by_cases hodd : t % 2 = 1
    · simp [hodd]
    · have ht2_ge : 1 ≤ t / 2 := by omega
      have ht2_lt : t / 2 < 2 ^ n := by rw [Nat.pow_succ] at hlt; omega
      have ih := ctzNat_lt n (t / 2) ht2_ge ht2_lt
      simp [hodd]; omega

theorem ctzNat_succ_fuel : ∀ (n t : Nat), 1 ≤ t → t < 2 ^ n →
    ctzNat (n + 1) t = ctzNat n t
  | 0, _, h1, hlt => by simp at hlt; omega
  | n + 1, t, h1, hlt => by
    change (if t % 2 == 1 then 0 else 1 + ctzNat (n + 1) (t / 2)) =
           (if t % 2 == 1 then 0 else 1 + ctzNat n (t / 2))
    by_cases hodd : t % 2 = 1
    · simp [hodd]
    · have ht2_ge : 1 ≤ t / 2 := by omega
      have ht2_lt : t / 2 < 2 ^ n := by rw [Nat.pow_succ] at hlt; omega
      simp [hodd, ctzNat_succ_fuel n (t / 2) ht2_ge ht2_lt]

theorem ctzNat_pow2 : ∀ (n : Nat), ctzNat (n + 1) (2 ^ n) = n
  | 0 => rfl
  | n + 1 => by
    change (if (2 ^ (n + 1)) % 2 == 1 then 0 else 1 + ctzNat (n + 1) ((2 ^ (n + 1)) / 2)) = n + 1
    have heven : (2 ^ (n + 1)) % 2 ≠ 1 := by rw [Nat.pow_succ]; omega
    have hdiv : (2 ^ (n + 1)) / 2 = 2 ^ n := by rw [Nat.pow_succ]; omega
    simp only [beq_iff_eq, heven, ↓reduceIte, hdiv, ctzNat_pow2 n]
    omega

theorem ctzNat_add_pow2 : ∀ (n t : Nat), 1 ≤ t → t < 2 ^ n →
    ctzNat (n + 1) (2 ^ n + t) = ctzNat n t
  | 0, _, h1, hlt => by simp at hlt; omega
  | n + 1, t, h1, hlt => by
    change (if (2 ^ (n + 1) + t) % 2 == 1 then 0 else 1 + ctzNat (n + 1) ((2 ^ (n + 1) + t) / 2)) =
           (if t % 2 == 1 then 0 else 1 + ctzNat n (t / 2))
    have hp_even : (2 ^ (n + 1)) % 2 = 0 := by rw [Nat.pow_succ]; omega
    by_cases hodd : t % 2 = 1
    · have hsum_odd : (2 ^ (n + 1) + t) % 2 = 1 := by omega
      simp [hodd, hsum_odd]
    · have hsum_even : (2 ^ (n + 1) + t) % 2 ≠ 1 := by omega
      have hdiv : (2 ^ (n + 1) + t) / 2 = 2 ^ n + t / 2 := by rw [Nat.pow_succ]; omega
      have ht2_ge : 1 ≤ t / 2 := by omega
      have ht2_lt : t / 2 < 2 ^ n := by rw [Nat.pow_succ] at hlt; omega
      simp only [beq_iff_eq, hodd, hsum_even, ↓reduceIte, hdiv,
                 ctzNat_add_pow2 n (t / 2) ht2_ge ht2_lt]

theorem topDownSpin_child (n s k : Nat) (hk : k < n) :
    topDownSpin n (negSpinMod3 s) k = topDownSpin (n + 1) s k := by
  unfold topDownSpin negSpinMod3
  by_cases heven : (n - 1 - k) % 2 = 0
  · have hodd : (n - k) % 2 ≠ 0 := by omega
    simp [heven, hodd]
  · have hev : (n - k) % 2 = 0 := by omega
    simp [heven, hev]
    omega

/-- Universal step-by-step identity between the recursive top-down schedule `hanoiMoves n s`
    and the binary-carry schedule `(ctzNat n t, topDownSpin n s (ctzNat n t))` for all `n, s, t ∈ ℕ`
    (`1 ≤ t < 2^n`). -/
theorem hanoiMoves_eq_ctz_schedule : ∀ (n s t : Nat), 1 ≤ t → t < 2 ^ n →
    (hanoiMoves n s)[t - 1]? = some (ctzNat n t, topDownSpin n s (ctzNat n t))
  | 0, _, _, h1, hlt => by simp at hlt; omega
  | n + 1, s, t, h1, hlt => by
    rw [← listGetOpt_eq_getElemOpt]
    simp only [hanoiMoves, List.append_assoc]
    rw [listGetOpt_append, hanoiMoves_length]
    have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    let cs := negSpinMod3 s
    by_cases hlt_half : t < 2 ^ n
    · have hidx_lt : t - 1 < 2 ^ n - 1 := by omega
      simp only [hidx_lt, ↓reduceIte, listGetOpt_eq_getElemOpt]
      rw [hanoiMoves_eq_ctz_schedule n cs t h1 hlt_half]
      have hk_lt := ctzNat_lt n t h1 hlt_half
      rw [ctzNat_succ_fuel n t h1 hlt_half, topDownSpin_child n s (ctzNat n t) hk_lt]
    · by_cases heq_half : t = 2 ^ n
      · subst t
        have hnot_lt : ¬ (2 ^ n - 1 < 2 ^ n - 1) := by omega
        have hsub0 : (2 ^ n - 1) - (2 ^ n - 1) = 0 := by omega
        simp only [hnot_lt, ↓reduceIte, hsub0, List.singleton_append, listGetOpt]
        rw [ctzNat_pow2 n]
        simp [topDownSpin]
      · have hgt_half : 2 ^ n < t := by omega
        let t' := t - 2 ^ n
        have ht'_ge : 1 ≤ t' := by dsimp [t']; omega
        have ht'_lt : t' < 2 ^ n := by dsimp [t']; rw [Nat.pow_succ] at hlt; omega
        have ht_decomp : t = 2 ^ n + t' := by dsimp [t']; omega
        have hnot_lt : ¬ (t - 1 < 2 ^ n - 1) := by omega
        have hsub : (t - 1) - (2 ^ n - 1) = (t' - 1) + 1 := by dsimp [t']; omega
        simp only [hnot_lt, ↓reduceIte, hsub, List.singleton_append]
        dsimp only [listGetOpt]
        rw [listGetOpt_eq_getElemOpt, hanoiMoves_eq_ctz_schedule n cs t' ht'_ge ht'_lt]
        have hk_lt := ctzNat_lt n t' ht'_ge ht'_lt
        rw [ht_decomp, ctzNat_add_pow2 n t' ht'_ge ht'_lt, topDownSpin_child n s (ctzNat n t') hk_lt]

end Distinguishability
