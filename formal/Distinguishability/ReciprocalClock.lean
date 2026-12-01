import Distinguishability.RelativityFromEcho

namespace Distinguishability

/-- A loaded contact serves the two opposite obligations before its own turn. -/
def sharedClockOffers : Nat → List (Option Bool)
  | 0 => [none]
  | k+1 => some false :: some true :: sharedClockOffers k

def sharedClockInterval (loads : List Nat) : Nat := (loads.flatMap sharedClockOffers).length

theorem shared_clock_one_contact (k : Nat) : (sharedClockOffers k).length = 1+2*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sharedClockOffers, List.length_cons, ih]; omega

theorem shared_clock_counts (loads : List Nat) :
    sharedClockInterval loads = loads.length+2*loads.sum := by
  induction loads with
  | nil => rfl
  | cons k ks ih =>
    simp only [sharedClockInterval, List.flatMap_cons, List.length_append, shared_clock_one_contact,
      List.length_cons, List.sum_cons]
    unfold sharedClockInterval at ih
    omega

theorem shared_clock_order_invariance (l r : List Nat) (perm : l.Perm r) :
    sharedClockInterval l = sharedClockInterval r := by
  have hs : l.sum = r.sum := by
    induction perm with
    | nil => rfl
    | cons x _ ih => simp only [List.sum_cons, ih]
    | swap x y rest => simp only [List.sum_cons]; omega
    | trans _ _ a b => exact a.trans b
  rw [shared_clock_counts, shared_clock_counts, perm.length_eq, hs]

theorem serial_load_bounds_inverse_period (base : Nat) (work : List Nat) (long : 3*base ≤ work.length) :
    3*base ≤ sharedClockInterval work := by rw [shared_clock_counts]; omega

/-- Every encountered address holds one pair on one of two clocks. Move
    available pairs to the other clock until the finite source is exhausted. -/
def movePairsRight : Nat → List Bool → List Bool
  | _, [] => []
  | 0, x::xs => x::xs
  | n+1, false::xs => true :: movePairsRight n xs
  | n+1, true::xs => true :: movePairsRight (n+1) xs

theorem transferred_pair_inventory (owners : List Bool) (k : Nat) :
    (movePairsRight k owners).length = owners.length ∧
      (movePairsRight k owners).count false = owners.count false - k := by
  induction owners generalizing k with
  | nil => simp [movePairsRight]
  | cons side rest ih =>
    cases k with
    | zero => simp [movePairsRight]
    | succ k =>
      cases side <;> simp [movePairsRight, ih] <;> omega

def ownerLoads (side : Bool) (owners : List Bool) : List Nat :=
  owners.map fun s => if s=side then 1 else 0

theorem owner_service_counts (owners : List Bool) (side : Bool) :
    sharedClockInterval (ownerLoads side owners) = owners.length + 2*owners.count side := by
  rw [shared_clock_counts]
  have h : (ownerLoads side owners).sum = owners.count side := by
    induction owners with
    | nil => rfl
    | cons s rest ih =>
      cases side <;> cases s <;> simp_all [ownerLoads] <;> omega
  rw [h]; simp [ownerLoads]

theorem clock_owner_partition (xs : List Bool) : xs.count false + xs.count true = xs.length := by
  induction xs with
  | nil => rfl
  | cons s rest ih => cases s <;> simp <;> omega

theorem paired_clock_finite_transfer (owners : List Bool) (k : Nat)
    (balanced : owners.count true = owners.count false) (available : k ≤ owners.count false) :
    let shifted := movePairsRight k owners
    sharedClockInterval (ownerLoads false shifted) = 2*(owners.length-k) ∧
    sharedClockInterval (ownerLoads true shifted) = 2*(owners.length+k) := by
  have h := transferred_pair_inventory owners k
  have co := clock_owner_partition owners
  have ct := clock_owner_partition (movePairsRight k owners)
  simp only [owner_service_counts]
  omega

/-- The neutral preparation owns at most half the available pairs on either
    side. Even a completely unloaded clock must service every address. -/
theorem paired_clock_reachable_bounds (owners : List Bool) (k : Nat)
    (balanced : owners.count true = owners.count false) (available : k ≤ owners.count false)
    (nonempty : 0 < owners.length) :
    let l := sharedClockInterval (ownerLoads false (movePairsRight k owners))
    let r := sharedClockInterval (ownerLoads true (movePairsRight k owners))
    2*k ≤ owners.length ∧ 0 < l ∧ owners.length ≤ l ∧ l ≤ r ∧ r ≤ 3*l ∧
      l+r = 4*owners.length ∧ (r = 3*l ↔ 2*k = owners.length) := by
  have counts := clock_owner_partition owners
  have h := paired_clock_finite_transfer owners k balanced available
  dsimp only at h ⊢
  omega

theorem nonempty_pair_inventory_cannot_transfer_all (owners : List Bool)
    (balanced : owners.count true = owners.count false) (live : 0 < owners.length) :
    ¬ owners.length ≤ owners.count false := by
  have := clock_owner_partition owners
  omega

/-- Any finite succession of positive clock readings has positive net rate.
    No uniform lower bound independent of the number of layers is assumed. -/
theorem positive_finite_clock_stack (rates : List Rat) (live : ∀ r ∈ rates, 0 < r) :
    0 < rates.foldr (· * ·) 1 := by
  induction rates with
  | nil => decide
  | cons r rs ih =>
    exact Rat.mul_pos (live r (by simp)) (ih (fun s mem => live s (by simp [mem])))

theorem smallest_clock_saturation :
    let owners := movePairsRight 1 [false,true]
    sharedClockInterval (ownerLoads false owners) = 2 ∧
    sharedClockInterval (ownerLoads true owners) = 6 := by decide

/-- Two allowed reversed preparations both run faster than their partners.
    Either may be encountered first by a moving probe. -/
theorem reversed_loads_do_not_fix_gradient :
    let owners := [false,true,false,true,false,true]
    let rate := fun k =>
      let moved := movePairsRight k owners
      (sharedClockInterval (ownerLoads true moved) : Rat) / sharedClockInterval (ownerLoads false moved)
    1 < rate 1 ∧ 1 < rate 2 ∧ rate 2 - rate 1 = 3/5 ∧ rate 1 - rate 2 = -3/5 := by
  decide +kernel

/-- Signed difference divided by the arithmetic mean of two measured periods. -/
def midpointClockContrast (t₁ t₂ : Rat) : Rat := 2*(t₂-t₁)/(t₂+t₁)

theorem measured_clock_midpoint_reconstructs_rate (a b : Rat) (ha : 0 < a) (hb : 0 < b) :
    let x := midpointClockContrast a b
    midpointClockContrast b a = -x ∧ (2-x)/(2+x) = a/b := by
  dsimp only [midpointClockContrast]
  have s : 0 < b+a := by grind
  have t := Rat.div_mul_cancel (a := 2*(b-a)) (Rat.ne_of_gt s)
  have t' := Rat.div_mul_cancel (a := 2*(a-b)) (Rat.ne_of_gt (show 0 < a+b by grind))
  have bpos : 2+2*(b-a)/(b+a) ≠ 0 := by
    intro h
    have := congrArg (· * (b+a)) h
    grind
  have n := Rat.div_mul_cancel (a := 2-2*(b-a)/(b+a)) bpos
  have m := Rat.div_mul_cancel (a := a) (Rat.ne_of_gt hb)
  constructor <;> grind

/-- Integer port counts give the numerator and denominator without a signed
    time or a preferred clock. -/
theorem shared_clock_mean_and_difference (left right : List Nat) (same : left.length=right.length) :
    let l := (sharedClockInterval left : Int)
    let r := (sharedClockInterval right : Int)
    r-l = 2*((right.sum:Int)-left.sum) ∧ r+l = 2*((left.length:Int)+left.sum+right.sum) := by
  simp only [shared_clock_counts]; push_cast; omega

/-- Ordinary reciprocity of two clock readings holds for any two positive
    periods, including clocks with an arbitrary response to an outside source. -/
theorem clock_exchange_is_reciprocal (a b : Rat) (ha : 0 < a) (hb : 0 < b) :
    a/b*(b/a) = 1 := by
  have := Rat.div_mul_cancel (a := a) (Rat.ne_of_gt hb)
  have := Rat.div_mul_cancel (a := b) (Rat.ne_of_gt ha)
  grind

/-- Here the same response is measured at opposite values of its physical
    argument. This is stronger than interchanging the numerator and denominator. -/
theorem reciprocal_clock_second_order (s a : Rat) :
    echoSeriesMul (1,s,a) (1,-s,a) = (1,0,0) ↔ 2*a=s*s := by
  simp only [echoSeriesMul, Prod.mk.injEq]; grind

def reciprocalClockJet (drop : Rat) : Rat × Rat × Rat := (1,-drop,drop*drop/2)

/-- Clearing the denominator of the two opposite affine service counts
    fixes the whole local jet, for every signed source strength. -/
theorem transferred_clock_jet_unique (drop slope curvature : Rat) :
    echoSeriesMul (1,drop/2,0) (1,slope,curvature) = (1,-drop/2,0) ↔
      ((1,slope,curvature) : Rat × Rat × Rat) = reciprocalClockJet drop := by
  simp only [echoSeriesMul, reciprocalClockJet, Prod.mk.injEq]; grind

theorem reciprocal_clock_product_any_depth (layers : List Rat) :
    layers.foldr (fun d rest => echoSeriesMul (reciprocalClockJet d) rest) (1,0,0) =
      reciprocalClockJet layers.sum := by
  induction layers with
  | nil => decide +kernel
  | cons d rest ih =>
    rw [List.foldr_cons, ih, List.sum_cons]
    simp only [reciprocalClockJet, echoSeriesMul, Prod.mk.injEq]; grind

/-- Unit Newtonian slope, reversible response at opposite potential, and
    optical slope two fix the orbital coefficient for any spatial curvature
    coefficient of second order in this isotropic geodesic experiment. -/
theorem reciprocal_clock_optics_force_six (a b c d linear quadratic : Rat)
    (mirror : echoSeriesMul (1,-1,a) (1,1,a) = (1,0,0))
    (optical : echoSeriesMul (1,-1,a) (1,2,d) = (1,b,c))
    (radial :
      let n := echoSeriesMul (1,-1,a) (1,-1,a)
      let w := echoSeriesMul (1,b,c) (1,b,c)
      echoSeriesMul n (0,linear,quadratic) = echoSeriesMul w (0,-n.2.1,-n.2.2)) :
    a=1/2 ∧ b=1 ∧ linear=2 ∧ quadratic=6 := by
  have ha := (reciprocal_clock_second_order (-1) a).1 (by simpa using mirror)
  have h := (echo_orbit_coefficient_unique a b c linear quadratic).1 radial
  simp only [echoSeriesMul, Prod.mk.injEq] at optical
  grind

/-- If p/q = U/2 + k U², the same bilateral quotient has a different clock
    coefficient referred to U. The coefficient of the orbit then changes too. -/
theorem even_load_changes_clock_and_orbit (k a : Rat) :
    echoSeriesMul (1,1/2,k) (1,-1,a) = (1,-1/2,-k) ↔
      a=1/2-2*k ∧ 3+4-2*a=6+4*k := by
  simp only [echoSeriesMul, Prod.mk.injEq]; grind

/-- Potential of the face between neighbouring integer shell labels. -/
def shellFaceTail (r : Rat) : Rat := 1/(4*r-2)

theorem shell_face_single_residual (r : Rat) (hr : 1 ≤ r) :
    let t := shellFaceTail r - shellFaceTail (r+1)
    0 ≤ t-1/(4*r*r+2) ∧ (4*r*r+2)*(t-1/(4*r*r+2)) = 3*t := by
  have sq : 1 ≤ r*r := by
    have := Rat.mul_le_mul_of_nonneg_right hr (show 0 ≤ r by grind)
    grind
  have h1 := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt (show 0 < 4*r-2 by grind))
  have h2 := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt (show 0 < 4*(r+1)-2 by grind))
  have h3 := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt (show 0 < 4*r*r-1 by grind))
  have h4 := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt (show 0 < 4*r*r+2 by grind))
  have tel : shellFaceTail r - shellFaceTail (r+1) = 1/(4*r*r-1) := by
    unfold shellFaceTail; grind
  have order := positive_reciprocal_order (4*r*r-1) (4*r*r+2) (by grind) (by grind)
  rw [tel]; constructor <;> grind

/-- Uniform finite-depth error. The leading potential is measured from the
    shell face; relative to the integer label it already has a quadratic term. -/
theorem shell_face_potential_bounds (n : Nat) (r : Rat) (hr : 1 ≤ r) :
    let t := shellFaceTail r - shellFaceTail (r+n)
    let error := t-unitShellPotential n r
    0 ≤ error ∧ (4*r*r+2)*error ≤ 3*t := by
  induction n generalizing r with
  | zero => simp [unitShellPotential]; grind
  | succ n ih =>
    have tail := ih (r+1) (by grind)
    have head := shell_face_single_residual r hr
    dsimp only at tail head ⊢
    have cap : 4*r*r+2 ≤ 4*(r+1)*(r+1)+2 := by grind
    have scaled := Rat.mul_le_mul_of_nonneg_right cap tail.1
    simp only [unitShellPotential]
    push_cast
    rw [show r+((n:Rat)+1) = r+1+n by grind]
    constructor <;> grind

theorem reciprocal_clock_witness_and_controls :
    (1-(1:Rat)/5)*(1+1/5) = 24/25 ∧
    ((1-(1:Rat)/10)/(1+1/10)) = 9/11 ∧
    (1+(1:Rat)/10)^2/(9/11) = 1331/900 ∧
    ((1+(1:Rat)/5)/(1-1/5)) = 3/2 ∧
    (19/21:Rat)^2 - 9/11 = 2/4851 := by decide +kernel

end Distinguishability
