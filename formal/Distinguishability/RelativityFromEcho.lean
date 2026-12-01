import Distinguishability.QuantumFromPeriods
import Distinguishability.ReturnSpaceAndSignedZero
import Distinguishability.MeasuredRatios

namespace Distinguishability

/-- The measured squared rest budget is the difference of two squared readings. -/
def echoMassSquared (p q : Nat) : Int :=
  ((p : Int)+q)^2 - ((p : Int)-q)^2

theorem light_cone_factorization (p q : Nat) :
    echoMassSquared p q = 4*(p : Int)*q := by unfold echoMassSquared; grind

theorem parallel_and_opposed_beams (p₁ p₂ p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    echoMassSquared (p₁+p₂) 0 = 0 ∧ 0 < echoMassSquared p q ∧
    ((p : Int)-q = 0 ↔ p=q) := by
  simp only [light_cone_factorization, Int.ofNat_zero, Int.mul_zero]
  have h := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) hp) hq
  exact ⟨True.intro, by exact_mod_cast h, by omega⟩

theorem one_ray_cannot_supply_massive_pair (p q r : Nat) (hp : 0 < p) (hq : 0 < q) :
    echoMassSquared p q ≠ echoMassSquared r 0 ∧
    echoMassSquared p q ≠ echoMassSquared 0 r := by
  have h := (parallel_and_opposed_beams 0 0 p q hp hq).2.1
  simp [light_cone_factorization] at h ⊢
  omega

/-- One equal share per echo address on the already identified three-channel graph. -/
theorem echo_shell_capacity_and_flux (r : Nat) :
    let k : Int := r+1
    let slots : Int := (l1Sphere3D (r+1)).length
    slots = 4*k*k+2 ∧ 4*k*k ≤ slots ∧ slots ≤ 4*k*(k+1) := by
  have h := (echo_ball_shell_and_finite_differences r).2.2.2.2.2.1
  dsimp only
  push_cast at *
  grind

/-- Potential drop across a finite series of shells for one conserved unit of
    loading shared equally between the addresses of each positive shell. -/
def unitShellPotential : Nat → Rat → Rat
  | 0, _ => 0
  | n+1, r => 1/(4*r*r+2) + unitShellPotential n (r+1)

theorem quarter_telescopes (r : Rat) (hr : 0 < r) :
    1/(4*r*(r+1)) = 1/(4*r)-1/(4*(r+1)) := by
  have hr' : 0 < r+1 := by grind
  have a := Rat.mul_pos (by decide +kernel : (0:Rat)<4) hr
  have b := Rat.mul_pos (by decide +kernel : (0:Rat)<4) hr'
  have c := Rat.mul_pos a hr'
  have := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt a)
  have := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt b)
  have := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt c)
  grind

theorem discrete_newton_potential_bounds (n : Nat) (r : Rat) (hr : 1 < r) :
    1/(4*r)-1/(4*(r+n)) ≤ unitShellPotential n r ∧
    unitShellPotential n r ≤ 1/(4*(r-1))-1/(4*(r+n-1)) := by
  induction n generalizing r with
  | zero => simp [unitShellPotential]; grind
  | succ n ih =>
    obtain ⟨hl,hh⟩ := ih (r+1) (by grind)
    have pos : 0 < 4*(r-1)*r :=
      Rat.mul_pos (Rat.mul_pos (by decide +kernel) (by grind)) (by grind)
    have left : 4*(r-1)*r ≤ 4*r*r+2 := by grind
    have right : 4*r*r+2 ≤ 4*r*(r+1) := by grind
    have x := positive_reciprocal_order _ _ pos left
    have y := positive_reciprocal_order _ _ (by grind) right
    have t := quarter_telescopes (r-1) (by grind)
    have u := quarter_telescopes r (by grind)
    rw [show r-1+1=r by grind] at t
    simp only [unitShellPotential]
    push_cast
    grind

/-- For U=x/y, the numerator on the left represents n=(1+U)/(1-U),
    after clearing the common denominator. The remainder is exact. -/
theorem echo_optical_remainder (x y : Int) :
    (y+x)*y^2 - (y-x)*(y^2+2*x*y+2*x^2) = 2*x^3 := by grind

theorem nonzero_optical_denominator {x y : Nat} (subcritical : x < y) : 0 < y-x := by omega

/-- Extra delay along successive segments. The first coordinate counts hops
    and the second is the potential sampled on that segment. -/
def firstOrderEchoDelay (path : List (Nat × Nat)) : Nat :=
  path.foldr (fun edge rest => edge.1 * (edge.2+edge.2) + rest) 0

theorem first_order_path_delay (path : List (Nat × Nat)) :
    firstOrderEchoDelay path = 2*(path.map (fun edge => edge.1*edge.2)).sum := by
  induction path with
  | nil => rfl
  | cons edge rest ih =>
    change edge.1 * (edge.2+edge.2) + firstOrderEchoDelay rest = _
    simp [ih, Nat.mul_add]; omega

theorem neighboring_rays_delay_gradient (a b : List (Nat × Nat)) :
    (firstOrderEchoDelay a : Int) - firstOrderEchoDelay b =
    2*((((a.map (fun e => e.1*e.2)).sum : Nat):Int) - (b.map (fun e => e.1*e.2)).sum) := by
  rw [first_order_path_delay,first_order_path_delay]; push_cast; omega

/-- Radial first integral of an isotropic geodesic *if* clocks read N=1-U,
    lengths read B=1+U and E is in rest units. The variable e is E squared.
    Multiplication by N squared leaves a polynomial identity. -/
theorem echo_radial_second_order (e u : Int) :
    (1+u)^2*(e-(1-u)^2) -
    (1-u)^2*((e-1)+(4*e-2)*u+(8*e-1)*u^2) =
    (12*e*u^3-8*e*u^4) := by grind

/-- Multiplication of series through order two; each triple of coefficients
    denotes the corresponding polynomial modulo the cube of the potential. -/
def echoSeriesMul (x y : Rat × Rat × Rat) : Rat × Rat × Rat :=
  (x.1*y.1, x.1*y.2.1+x.2.1*y.1, x.1*y.2.2+x.2.1*y.2.1+x.2.2*y.1)

/-- Multiply back the radial first integral by the squared lapse. Independent
    clock and length coefficients are retained until the result is determined. -/
theorem echo_orbit_coefficient_unique (a b c linear quadratic : Rat) :
    let N := echoSeriesMul (1,-1,a) (1,-1,a)
    let B := echoSeriesMul (1,b,c) (1,b,c)
    echoSeriesMul N (0,linear,quadratic) = echoSeriesMul B (0,-N.2.1,-N.2.2) ↔
      linear=2 ∧ quadratic=3+4*b-2*a := by
  simp only [echoSeriesMul, Prod.mk.injEq]; grind

theorem linear_clock_orbit_vs_schwarzschild :
    (3+4*(1:Int)-0 = 7) ∧ (3+4*(1:Int)-1 = 6) := by decide

/-- Exact witness of optical degeneracy: multiplying both metric factors by a
    common quadratic correction preserves their ratio at every radius. -/
theorem same_optics_different_clock (a u : Int) :
    ((1+u)*(1+a*u^2))*(1-u) = ((1-u)*(1+a*u^2))*(1+u) := by grind

/-- In the weak optical ray comparison take u = (R+z)/b. The first
    component of each jet is the value and the next its linear variation.
    dz/R has coefficient 1/u and b² dz/R³ equals the change of z/R. -/
theorem weak_ray_delay_and_bending (u b R dz tangent : Rat)
    (hu : 0 < u) (hb : 0 < b)
    (radius : 2*u*R = b*(u*u+1)) (path : 2*u*u*dz = b*(u*u+1))
    (direction : (u*u+1)^2*tangent = 4*u) :
    0 < R ∧ dz/R = 1/u ∧ b*b*dz = tangent*R^3 := by
  have square := Rat.mul_pos hu hu
  have positive := Rat.mul_pos hb (show 0 < u*u+1 by grind)
  have pr : 0 < R := by
    by_cases h : 0 < R
    · exact h
    · have := Rat.mul_le_mul_of_nonneg_left (show R ≤ 0 by grind) (show 0 ≤ 2*u by grind)
      grind
  have h1 := Rat.div_mul_cancel (a := dz) (Rat.ne_of_gt pr)
  have h2 := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt hu)
  refine ⟨pr, ?_, ?_⟩ <;> grind

/-- The symmetric ray segment from 1/u to u omits exactly the last term
    from the full bend of 4m/b in the inverse-radius weak field. -/
theorem weak_ray_bending_endpoints (u m b : Rat) (hu : 1 ≤ u) (hb : 0 < b) :
    2*m/b*( (u^2-1)/(u^2+1) - (1-u^2)/(1+u^2) ) +
      8*m/(b*(u^2+1)) = 4*m/b := by
  have sq := Rat.mul_pos (show 0 < u by grind) (show 0 < u by grind)
  have hz : 0 < u^2+1 := by grind
  have h1 := Rat.div_mul_cancel (a := u^2-1) (Rat.ne_of_gt hz)
  have h2 := Rat.div_mul_cancel (a := 1-u^2) (Rat.ne_of_gt (show 0 < 1+u^2 by grind))
  have h3 := Rat.div_mul_cancel (a := 8*m) (Rat.ne_of_gt (Rat.mul_pos hb hz))
  have h4 := Rat.div_mul_cancel (a := 4*m) (Rat.ne_of_gt hb)
  have h5 := Rat.div_mul_cancel (a := 2*m) (Rat.ne_of_gt hb)
  grind

theorem finite_hinge_and_closed_aperture (m period width transit : Nat)
    (hp : 0 < period) (hw : 0 < width) (hw' : width ≤ period)
    (slow : period-width < transit) :
    det6 (gram6D1 m) = 0 ∧ ∀ origin, encountersBarrier period width origin transit := by
  exact ⟨(d1_locked_pair_hinge_and_rank5_all_n_ge_8 m).2.2.2.2.2.2.1,
    fun origin => impenetrable_boundary_of_slower_probe _ _ _ _ hp hw hw' slow⟩

theorem transmitting_path_has_positive_gap (period width transit phase : Nat)
    (hp : 0 < period) (hw : 0 < width) (hw' : width ≤ period) (ht : 0 < transit)
    (passes : ¬ encountersBarrier period width phase transit) :
    transit ≤ period-width ∧ 0 < period-width := by
  have h : ¬ period-width < transit :=
    fun slow => passes (impenetrable_boundary_of_slower_probe _ _ _ _ hp hw hw' slow)
  omega

theorem echo_revival_iff (a b k : Nat) :
    k % a = 0 ∧ k % b = 0 ↔ Nat.lcm a b ∣ k := by
  rw [Nat.lcm_dvd_iff, Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]

theorem echo_first_positive_revival (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    0 < Nat.lcm a b ∧ (Nat.lcm a b % a = 0 ∧ Nat.lcm a b % b = 0) ∧
    ∀ k, 0 < k → k % a = 0 → k % b = 0 → Nat.lcm a b ≤ k := by
  refine ⟨Nat.lcm_pos ha hb, (echo_revival_iff ..).2 (Nat.dvd_refl _), ?_⟩
  exact fun k hk h1 h2 => Nat.le_of_dvd hk ((echo_revival_iff a b k).1 ⟨h1,h2⟩)

theorem echo_bezout_witness (a b : Nat) :
    ∃ x y : Int, (a : Int)*x+(b : Int)*y = ((Nat.gcd a b : Nat) : Int) := by
  cases a with
  | zero => exact ⟨0,1,by simp⟩
  | succ a =>
    obtain ⟨x,y,h⟩ := echo_bezout_witness (b%(a+1)) (a+1)
    have eq := congrArg Int.ofNat (Nat.mod_add_div b (a+1))
    change (↑(b%(a+1) + (a+1)*(b/(a+1))) : Int) = (b:Int) at eq
    push_cast at eq
    refine ⟨y-(b/(a+1):Nat)*x,x,?_⟩
    rw [Nat.gcd_rec (a+1) b]
    push_cast at *
    grind
termination_by a
decreasing_by
  have h : b % (a+1) < a+1 := Nat.mod_lt _ (Nat.zero_lt_succ a)
  omega

/-- Arbitrary initial phases meet exactly when their difference is a multiple
    of the shared divisor. A signed origin keeps the construction symmetric. -/
theorem offset_echo_revival_iff (p q : Nat) (a b : Int) :
    (∃ t : Int, (p:Int) ∣ t-a ∧ (q:Int) ∣ t-b) ↔ ((Nat.gcd p q : Nat) : Int) ∣ b-a := by
  constructor
  · rintro ⟨t,hp,hq⟩
    have left := Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left p q)) hp
    have right := Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right p q)) hq
    exact (show t-a-(t-b) = b-a by omega) ▸ Int.dvd_sub left right
  · rintro ⟨k,h⟩
    obtain ⟨x,y,bez⟩ := echo_bezout_witness p q
    refine ⟨a+(p:Int)*x*k, ⟨x*k,by grind⟩, ⟨-y*k,?_⟩⟩
    grind

theorem spinor_relative_sheet_at_return (q k : Nat) (hq : 0 < q) :
    spinorResidue q (2*k+1) q = q ∧ spinorResidue q (2*k) q = 0 ∧
    spinorResidue (q+q) (2*k+1) q = 0 := by
  refine ⟨spinor_teleport_single_return_inverts_sheet k q hq, ?_, ?_⟩
  · rw [spinorResidue, show q*(2*k) = k*(2*q) by grind, Nat.mul_mod_left]
  · rw [show q+q = 0+2*q by omega, spinor_teleport_double_return]
    simp [spinorResidue]

theorem sheet_readout_at_reference_return (p q : Nat) (hq : 0 < q) :
    spinorResidue q p q = if p%2 = 0 then 0 else q := by
  have pair := spinor_relative_sheet_at_return q (p/2) hq
  split
  · exact (show 2*(p/2)=p by omega) ▸ pair.2.1
  · exact (show 2*(p/2)+1=p by omega) ▸ pair.1

theorem two_free_arms_agree_iff_same_parity (p s q : Nat) (hq : 0 < q) :
    (spinorResidue q p q = spinorResidue q s q) ↔ p%2 = s%2 := by
  rw [sheet_readout_at_reference_return p q hq, sheet_readout_at_reference_return s q hq]
  split <;> split <;> omega

/-- An early arrival must survive until the late arrival. A common shift of
    both arrival times has no effect, including the equality boundary. -/
def sharedAperture (a b width : Nat) : Prop :=
  ∃ meet, a ≤ meet ∧ meet ≤ a+width ∧ b ≤ meet ∧ meet ≤ b+width

theorem packet_breakup_threshold (a b width : Nat) :
    sharedAperture a b width ↔ max a b - min a b ≤ width := by
  constructor
  · rintro ⟨meet, ha, ha', hb, hb'⟩; omega
  · intro h; exact ⟨max a b, by omega, by omega, by omega, by omega⟩

theorem packet_breakup_origin (a b width shift : Nat) :
    sharedAperture (a+shift) (b+shift) width ↔ sharedAperture a b width := by
  rw [packet_breakup_threshold, packet_breakup_threshold]; omega

theorem unequal_release_offsets_miss : ¬ ∃ n : Nat, n % 2 = 0 ∧ n % 4 = 1 := by
  omega

end Distinguishability
