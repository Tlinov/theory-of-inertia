namespace TheoryOfInertia

/-!
# Foundations of the Theory of Inertia

Machine-checked formalization in Lean 4 (exact integer arithmetic, zero floating-point operations,
standard kernel foundations only) of the primary principles of the Theory of Inertia:

1. **Primary Inertia vs. Emergent Time and Space**:
   undisturbed continuation has a single indistinguishable state; mutual opposition on an even
   cycle `2q` has `q` (`1/2`) as its unique non-zero self-inverse phase (`-1/2 ≡ +1/2 mod 1`);
   conjugate half-inertias conserve `A ⊕ B = 1`; direction is indistinguishable at `N = 2` and
   strictly distinguishable if and only if `N ≥ 3`.
2. **Simultaneous Emergence of Mechanical Impenetrability and Vacuum Gap**:
   one and the same periodic inertia of period `TA` and contact width `w` is mechanically
   impenetrable (`100%` encounter across all entry phases) to any slower probe `TB > TA - w`,
   yet opens non-empty encounter-free vacuum windows to any faster probe `TB ≤ TA - w`, as well
   as stroboscopic resonant transparency at commensurate phase lock.
3. **Coexistence of Internal Rigidity and External Mobility / Rotation**:
   uniform phase advance relative to a third inertia `C` preserves internal modular separation
   identically while sweeping across all `N` external orientations.
4. **Relativistic Velocity Addition and Electro-Magnetic Mixing from Oriented Inertia**:
   multiplication of counter-continuation ratios `(p1 * p2, q1 * q2)` identically yields
   Einstein's velocity addition law; counter-circulating opposite polarities cancel net electric
   polarity while doubling oriented magnetic moment; reciprocal inertia scaling induces non-zero
   net density from a rest-neutral current.
5. **Nested Continued-Fraction Towers and Unimodular Dimensional Collapse (`GL(5, ℤ)`)**:
   exact Bézout determinant `±1` and coprimality of continued-fraction convergents
   `[a0; a1, ..., ak]`, and the unimodular `ℤ`-basis isomorphism collapsing the 5-dimensional SI
   lattice `(L, T, M, I, Θ)` under `c = h = e = k_B = 1` onto integer powers
   `s^(L + T - M - I - Θ)` of a single period.
-/

-- ============================================================================
-- 1. Primary Inertia, Unique Symmetric Half-Turn, and Direction Threshold
-- ============================================================================

def iterSelf {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iterSelf f n (f x)

theorem isolated_inertia_undistinguishable {α : Type} (a : α) (n : Nat) :
    iterSelf (fun x => x) n a = a := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

theorem half_turn_unique_symmetric_opposition (q delta : Nat) (hd : delta < 2 * q) :
    (delta + delta) % (2 * q) = 0 ↔ delta = 0 ∨ delta = q := by
  constructor
  · intro hmod
    by_cases h0 : delta = 0
    · exact Or.inl h0
    · by_cases hq_eq : delta = q
      · exact Or.inr hq_eq
      · by_cases hlt : delta < q
        · have hsum_lt : delta + delta < 2 * q := by omega
          have hm : (delta + delta) % (2 * q) = delta + delta := Nat.mod_eq_of_lt hsum_lt
          omega
        · have hdecomp : delta + delta = (2 * delta - 2 * q) + 2 * q := by omega
          have hrem_lt : 2 * delta - 2 * q < 2 * q := by omega
          rw [hdecomp, Nat.add_mod_right, Nat.mod_eq_of_lt hrem_lt] at hmod
          omega
  · intro hor
    cases hor with
    | inl h0 =>
        rw [h0]
        simp
    | inr hq_eq =>
        rw [hq_eq]
        have htwo : q + q = 2 * q := by omega
        rw [htwo, Nat.mod_self]

def conjPhaseA (a n : Nat) : Nat := (a + n) % 2
def conjPhaseB (a n : Nat) : Nat := (a + 1 + n) % 2

theorem conjugate_half_inertias_conserve_opposition (a n : Nat) :
    conjPhaseA a n ≠ conjPhaseB a n ∧ (conjPhaseA a n + conjPhaseB a n) % 2 = 1 := by
  unfold conjPhaseA conjPhaseB
  omega

theorem direction_indistinguishable_at_two :
    (1 : Nat) % 2 = (2 - 1) % 2 := by
  decide

theorem direction_distinguishable_iff_ge_three (N : Nat) (hN : 2 ≤ N) :
    (1 % N ≠ (N - 1) % N) ↔ 3 ≤ N := by
  constructor
  · intro hne
    by_cases h3 : 3 ≤ N
    · exact h3
    · have h2 : N = 2 := by omega
      subst h2
      exfalso
      exact hne rfl
  · intro h3
    have h1 : 1 < N := by omega
    have h2 : N - 1 < N := by omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
    omega

-- ============================================================================
-- 2. Simultaneous Emergence of Solid Impenetrability and Vacuum Gap
-- ============================================================================

def encountersBarrier (TA w phi0 TB : Nat) : Prop :=
  ∃ t : Nat, t < TB ∧ (phi0 + t) % TA < w

theorem impenetrable_boundary_of_slower_probe
    (TA w phi0 TB : Nat) (hTA : 0 < TA) (hw : 1 ≤ w) (hw_le : w ≤ TA) (hSlow : TA - w < TB) :
    encountersBarrier TA w phi0 TB := by
  let r := phi0 % TA
  have hr_lt : r < TA := Nat.mod_lt phi0 hTA
  by_cases hr_hit : r < w
  · refine ⟨0, by omega, ?_⟩
    simpa [r] using hr_hit
  · refine ⟨TA - r, by omega, ?_⟩
    have hdiv : TA * (phi0 / TA) + r = phi0 := Nat.div_add_mod phi0 TA
    have hmult : phi0 + (TA - r) = (phi0 / TA + 1) * TA := by
      have h1 : TA * (phi0 / TA + 1) = TA * (phi0 / TA) + TA := Nat.mul_add_one TA (phi0 / TA)
      have h2 : (phi0 / TA + 1) * TA = TA * (phi0 / TA + 1) := Nat.mul_comm _ _
      omega
    rw [hmult, Nat.mul_mod_left]
    omega

theorem vacuum_window_of_faster_probe
    (TA w phi0 TB : Nat) (hLow : w ≤ phi0) (hHigh : phi0 + TB ≤ TA) :
    ¬ encountersBarrier TA w phi0 TB := by
  intro ⟨t, ht_lt, hhit⟩
  have hlt : phi0 + t < TA := by omega
  rw [Nat.mod_eq_of_lt hlt] at hhit
  omega

theorem vacuum_window_exists_when_faster_than_gap
    (TA w TB : Nat) (hTB : 1 ≤ TB) (hFast : w + TB ≤ TA) :
    ∃ phi0 : Nat, phi0 < TA ∧ ¬ encountersBarrier TA w phi0 TB := by
  refine ⟨w, by omega, ?_⟩
  exact vacuum_window_of_faster_probe TA w w TB (Nat.le_refl w) hFast

theorem stroboscopic_resonant_transparency
    (TA w r k : Nat) (hr_low : w ≤ r) (hr_lt : r < TA) :
    (r + k * TA) % TA ≥ w := by
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
  exact hr_low

-- ============================================================================
-- 3. Coexistence of Internal Rigidity and External Mobility / Rotation
-- ============================================================================

def modPhaseDiff (N b a : Nat) : Nat :=
  (b % N + N - a % N) % N

theorem add_sub_mod_wrap (x N : Nat) (hx_ge : N ≤ x) (hx_lt : x < 2 * N) :
    x % N = x - N := by
  have hlt : x - N < N := by omega
  have hdecomp : x = (x - N) + N := by omega
  conv => lhs; rw [hdecomp]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

theorem internal_rigidity_under_external_rotation
    (N phiA phiB delta : Nat) (hN : 0 < N) :
    modPhaseDiff N (phiB + delta) (phiA + delta) = modPhaseDiff N phiB phiA := by
  unfold modPhaseDiff
  let rA := phiA % N
  let rB := phiB % N
  let rD := delta % N
  have hrA : rA < N := Nat.mod_lt phiA hN
  have hrB : rB < N := Nat.mod_lt phiB hN
  have hrD : rD < N := Nat.mod_lt delta hN
  have hB : (phiB + delta) % N = (rB + rD) % N := Nat.add_mod phiB delta N
  have hA : (phiA + delta) % N = (rA + rD) % N := Nat.add_mod phiA delta N
  rw [hB, hA]
  by_cases hbWrap : rB + rD < N
  · have hmB : (rB + rD) % N = rB + rD := Nat.mod_eq_of_lt hbWrap
    by_cases haWrap : rA + rD < N
    · have hmA : (rA + rD) % N = rA + rD := Nat.mod_eq_of_lt haWrap
      rw [hmB, hmA]
      have heq : rB + rD + N - (rA + rD) = rB + N - rA := by omega
      rw [heq]
    · have hmA : (rA + rD) % N = rA + rD - N :=
        add_sub_mod_wrap (rA + rD) N (by omega) (by omega)
      rw [hmB, hmA]
      have heq : rB + rD + N - (rA + rD - N) = (rB + N - rA) + N := by omega
      rw [heq, Nat.add_mod_right]
  · have hmB : (rB + rD) % N = rB + rD - N :=
      add_sub_mod_wrap (rB + rD) N (by omega) (by omega)
    by_cases haWrap : rA + rD < N
    · have hmA : (rA + rD) % N = rA + rD := Nat.mod_eq_of_lt haWrap
      rw [hmB, hmA]
      have heq : rB + N - rA = (rB + rD - N + N - (rA + rD)) + N := by omega
      rw [heq, Nat.add_mod_right]
    · have hmA : (rA + rD) % N = rA + rD - N :=
        add_sub_mod_wrap (rA + rD) N (by omega) (by omega)
      rw [hmB, hmA]
      have heq : rB + rD - N + N - (rA + rD - N) = rB + N - rA := by omega
      rw [heq]

theorem external_rotation_sweeps_all_orientations
    (N delta : Nat) (hd : delta < N) :
    modPhaseDiff N delta 0 = delta := by
  unfold modPhaseDiff
  have hm0 : 0 % N = 0 := Nat.zero_mod N
  have hmd : delta % N = delta := Nat.mod_eq_of_lt hd
  rw [hm0, hmd]
  have hsum : delta + N - 0 = delta + N := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hd]

-- ============================================================================
-- 4. Relativistic Velocity Addition and Oriented Magnetic Coupling
-- ============================================================================

theorem period_ratio_mul_gives_relativistic_velocity_addition (p1 q1 p2 q2 : Int) :
    let T1 := p1 + q1
    let X1 := p1 - q1
    let T2 := p2 + q2
    let X2 := p2 - q2
    let p12 := p1 * p2
    let q12 := q1 * q2
    let T12 := p12 + q12
    let X12 := p12 - q12
    2 * T12 = T1 * T2 + X1 * X2 ∧
    2 * X12 = X1 * T2 + T1 * X2 ∧
    X12 * (T1 * T2 + X1 * X2) = T12 * (X1 * T2 + T1 * X2) := by
  dsimp
  grind

theorem neutral_counter_loop_carries_magnetic_orientation (e w : Int) :
    let qPlus := e
    let qMinus := -e
    let wPlus := w
    let wMinus := -w
    qPlus + qMinus = 0 ∧
    qPlus * wPlus + qMinus * wMinus = 2 * e * w ∧
    (qPlus * (-wPlus) + qMinus * (-wMinus)) = -(2 * e * w) := by
  dsimp
  grind

theorem reciprocal_scale_induces_net_density_from_neutral_current
    (pPlus qPlus pMinus qMinus kSq : Int)
    (hNeutral : pPlus + qPlus = pMinus + qMinus) :
    let T'Plus := kSq * pPlus + qPlus
    let T'Minus := kSq * pMinus + qMinus
    let XPlus := pPlus - qPlus
    let XMinus := pMinus - qMinus
    2 * (T'Plus - T'Minus) = (kSq - 1) * (XPlus - XMinus) := by
  dsimp
  grind

-- ============================================================================
-- 5. Nested Continued-Fraction Towers and Unimodular Dimensional Collapse
-- ============================================================================

structure CFMatNat where
  p1 : Nat
  p0 : Nat
  q1 : Nat
  q0 : Nat
  deriving DecidableEq, Repr

def cfIdNat : CFMatNat := ⟨1, 0, 0, 1⟩
def cfStepNat (a : Nat) : CFMatNat := ⟨a, 1, 1, 0⟩

def cfMulNat (A B : CFMatNat) : CFMatNat :=
  ⟨A.p1 * B.p1 + A.p0 * B.q1,
   A.p1 * B.p0 + A.p0 * B.q0,
   A.q1 * B.p1 + A.q0 * B.q1,
   A.q1 * B.p0 + A.q0 * B.q0⟩

def cfTowerNat : List Nat → CFMatNat
  | [] => cfIdNat
  | a :: as => cfMulNat (cfStepNat a) (cfTowerNat as)

theorem cfTowerNat_bezout_unit (as : List Nat) :
    let M := cfTowerNat as
    M.p1 * M.q0 = M.p0 * M.q1 + 1 ∨ M.p0 * M.q1 = M.p1 * M.q0 + 1 := by
  induction as with
  | nil =>
      exact Or.inl rfl
  | cons a rest ih =>
      dsimp [cfTowerNat, cfMulNat, cfStepNat] at *
      cases ih with
      | inl hEven =>
          right
          grind
      | inr hOdd =>
          left
          grind

theorem dvd_diff_one_implies_one (g a b : Nat) (ha : g ∣ a) (hb : g ∣ b) (h1 : a = b + 1) :
    g = 1 := by
  rcases ha with ⟨ka, rfl⟩
  rcases hb with ⟨kb, rfl⟩
  have hsub : g * (ka - kb) = 1 := by
    have hge : kb ≤ ka := by
      by_cases hlt : ka < kb
      · have hmul : g * ka ≤ g * kb := Nat.mul_le_mul_left g (Nat.le_of_lt hlt)
        omega
      · omega
    rw [Nat.mul_sub_left_distrib]
    omega
  exact Nat.eq_one_of_dvd_one ⟨ka - kb, hsub.symm⟩

theorem cfTowerNat_coprime_convergents (as : List Nat) :
    Nat.gcd (cfTowerNat as).p1 (cfTowerNat as).q1 = 1 := by
  let M := cfTowerNat as
  let g := Nat.gcd M.p1 M.q1
  have hp : g ∣ M.p1 := Nat.gcd_dvd_left M.p1 M.q1
  have hq : g ∣ M.q1 := Nat.gcd_dvd_right M.p1 M.q1
  have hpq0 : g ∣ M.p1 * M.q0 := Nat.dvd_mul_right_of_dvd hp M.q0
  have hqp0 : g ∣ M.p0 * M.q1 := Nat.dvd_mul_left_of_dvd hq M.p0
  cases cfTowerNat_bezout_unit as with
  | inl hEven =>
      exact dvd_diff_one_implies_one g (M.p1 * M.q0) (M.p0 * M.q1) hpq0 hqp0 hEven
  | inr hOdd =>
      exact dvd_diff_one_implies_one g (M.p0 * M.q1) (M.p1 * M.q0) hqp0 hpq0 hOdd

def cfEvalRatio (as : List Nat) : Nat × Nat :=
  let M := cfTowerNat as
  (M.p1, M.q1)

theorem cf_example_923_over_100 :
    cfEvalRatio [9, 4, 2, 1, 7] = (923, 100) := by
  decide

theorem cf_example_alpha_depth3 :
    cfEvalRatio [137, 27, 1] = (3837, 28) := by
  decide

theorem cf_example_alpha_depth4 :
    cfEvalRatio [137, 27, 1, 3] = (15211, 111) := by
  decide

/-! ### Unimodular `GL(5, ℤ)` Dimensional Collapse of All Physical Constants -/

structure SIDim where
  L : Int
  T : Int
  M : Int
  I : Int
  Theta : Int
  deriving DecidableEq, Repr

def siAdd (a b : SIDim) : SIDim :=
  ⟨a.L + b.L, a.T + b.T, a.M + b.M, a.I + b.I, a.Theta + b.Theta⟩

def siScale (n : Int) (a : SIDim) : SIDim :=
  ⟨n * a.L, n * a.T, n * a.M, n * a.I, n * a.Theta⟩

def dimPeriod : SIDim := ⟨0, 1, 0, 0, 0⟩
def dimLightC : SIDim := ⟨1, -1, 0, 0, 0⟩
def dimActionH : SIDim := ⟨2, -1, 1, 0, 0⟩
def dimChargeE : SIDim := ⟨0, 1, 0, 1, 0⟩
def dimBoltzmannK : SIDim := ⟨2, -2, 1, 0, -1⟩

def inertiaExponent (d : SIDim) : Int :=
  d.L + d.T - d.M - d.I - d.Theta

def reconstructFromBasis (ns nc nh ne nk : Int) : SIDim :=
  siAdd (siScale ns dimPeriod)
    (siAdd (siScale nc dimLightC)
      (siAdd (siScale nh dimActionH)
        (siAdd (siScale ne dimChargeE) (siScale nk dimBoltzmannK))))

theorem inertiaExponent_canonical_basis :
    inertiaExponent dimPeriod = 1 ∧
    inertiaExponent dimLightC = 0 ∧
    inertiaExponent dimActionH = 0 ∧
    inertiaExponent dimChargeE = 0 ∧
    inertiaExponent dimBoltzmannK = 0 := by
  unfold inertiaExponent dimPeriod dimLightC dimActionH dimChargeE dimBoltzmannK
  decide

theorem inertiaExponent_linear (m n : Int) (a b : SIDim) :
    inertiaExponent (siAdd (siScale m a) (siScale n b)) =
      m * inertiaExponent a + n * inertiaExponent b := by
  unfold inertiaExponent siAdd siScale
  grind

theorem si_dimension_unimodular_decomposition (d : SIDim) :
    reconstructFromBasis
      (inertiaExponent d)
      (d.L - 2 * d.M)
      (d.M + d.Theta)
      d.I
      (-d.Theta) = d := by
  cases d
  unfold reconstructFromBasis inertiaExponent siAdd siScale
    dimPeriod dimLightC dimActionH dimChargeE dimBoltzmannK
  simp
  grind

theorem si_dimension_unimodular_unique (d : SIDim) (ns nc nh ne nk : Int)
    (hEq : reconstructFromBasis ns nc nh ne nk = d) :
    ns = inertiaExponent d ∧
    nc = d.L - 2 * d.M ∧
    nh = d.M + d.Theta ∧
    ne = d.I ∧
    nk = -d.Theta := by
  cases d
  unfold reconstructFromBasis inertiaExponent siAdd siScale
    dimPeriod dimLightC dimActionH dimChargeE dimBoltzmannK at *
  injection hEq with hL hT hM hI hTh
  grind

theorem physical_quantities_collapse_to_period_powers :
    -- Volume (L^3) -> s^3; Area (L^2) & Gravitation G (L^3 T^-2 M^-1) -> s^2
    inertiaExponent ⟨3, 0, 0, 0, 0⟩ = 3 ∧
    inertiaExponent ⟨2, 0, 0, 0, 0⟩ = 2 ∧
    inertiaExponent ⟨3, -2, -1, 0, 0⟩ = 2 ∧
    -- Length (L) & Period (T) -> s^1
    inertiaExponent ⟨1, 0, 0, 0, 0⟩ = 1 ∧
    inertiaExponent ⟨0, 1, 0, 0, 0⟩ = 1 ∧
    -- Magnetic flux (M L^2 T^-2 I^-1), Resistance (M L^2 T^-3 I^-2), Conductance -> s^0
    inertiaExponent ⟨2, -2, 1, -1, 0⟩ = 0 ∧
    inertiaExponent ⟨2, -3, 1, -2, 0⟩ = 0 ∧
    inertiaExponent ⟨-2, 3, -1, 2, 0⟩ = 0 ∧
    -- Mass (M), Energy (M L^2 T^-2), Momentum (M L T^-1), Temperature (Theta), Accel (L T^-2) -> s^-1
    inertiaExponent ⟨0, 0, 1, 0, 0⟩ = -1 ∧
    inertiaExponent ⟨2, -2, 1, 0, 0⟩ = -1 ∧
    inertiaExponent ⟨1, -1, 1, 0, 0⟩ = -1 ∧
    inertiaExponent ⟨0, 0, 0, 0, 1⟩ = -1 ∧
    inertiaExponent ⟨1, -2, 0, 0, 0⟩ = -1 ∧
    -- Force (M L T^-2) & Power (M L^2 T^-3) -> s^-2
    inertiaExponent ⟨1, -2, 1, 0, 0⟩ = -2 ∧
    inertiaExponent ⟨2, -3, 1, 0, 0⟩ = -2 ∧
    -- Mass density (M L^-3) & Pressure (M L^-1 T^-2) -> s^-4
    inertiaExponent ⟨-3, 0, 1, 0, 0⟩ = -4 ∧
    inertiaExponent ⟨-1, -2, 1, 0, 0⟩ = -4 := by
  unfold inertiaExponent
  decide

end TheoryOfInertia
