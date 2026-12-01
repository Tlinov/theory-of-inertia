namespace Distinguishability

/-- On the three ways to place a reversed sheet, each of the three pair
    exchanges sends each component to a different position. -/
def spinExchange (v : Int × Int × Int) : Int × Int × Int :=
  let (a,b,c) := v
  (2*(b+c+a)-3*a, 2*(a+b+c)-3*b, 2*(c+a+b)-3*c)

theorem spin_exchange_spectrum (a b c : Int) :
    spinExchange (spinExchange (a,b,c)) = (9*a,9*b,9*c) ∧
    (spinExchange (a,b,c) = (-3*a,-3*b,-3*c) ↔ a+b+c = 0) := by
  simp only [spinExchange, Prod.mk.injEq]; constructor <;> omega

theorem symmetric_pair_spin_half (x y : Int) :
    spinExchange (x,x,y) = (-3*x,-3*x,-3*y) ↔ y = -2*x := by
  rw [(spin_exchange_spectrum x x y).2]; omega

/-- Integer numerator before division by the norm and a common magneton.
    The two identical slots have charge a, the third has charge b. -/
def threeSlotMoment (a b x y : Int) : Int := 2*x*x*b+y*y*(2*a-b)
def threeSlotNorm (x y : Int) : Int := 2*x*x+y*y

theorem nucleon_charge_thirds (a b unit : Int) (charged : 2*a+b=unit) (neutral : a+2*b=0) :
    3*a=2*unit ∧ 3*b = -unit := by omega

theorem nucleon_tree_moment_ratio (a b x y u v : Int)
    (neutral : a+2*b=0)
    (p : spinExchange (x,x,y) = (-3*x,-3*x,-3*y))
    (n : spinExchange (u,u,v) = (-3*u,-3*u,-3*v)) :
    2*threeSlotMoment a b x y * threeSlotNorm u v =
      -3*threeSlotMoment b a u v * threeSlotNorm x y := by
  rw [symmetric_pair_spin_half] at p n
  subst y; subst v
  have ha : a = -2*b := by omega
  rw [ha]; unfold threeSlotMoment threeSlotNorm; grind

theorem nucleon_moment_witness_and_control :
    spinExchange (1,1,-2) = (-3,-3,6) ∧ threeSlotNorm 1 (-2) = 6 ∧
    threeSlotMoment 2 (-1) 1 (-2) = 18 ∧ threeSlotMoment (-1) 2 1 (-2) = -12 ∧
    threeSlotMoment 2 (-1) 0 1 = 5 ∧ threeSlotMoment (-1) 2 0 1 = -4 := by decide

theorem equal_third_debt_closes_first_at_three (k : Nat) :
    (k % 3 = 0 ↔ 3 ∣ k) ∧ (2*k % 3 = 0 ↔ 3 ∣ k) := by omega

/-- Oriented overlap between successive three-slot spin readings. -/
def cyclicSpinCurrent (v w : Int × Int × Int) : Int :=
  let (a,b,c) := v
  let (d,e,f) := w
  a*e + b*f + c*d - d*b - e*c - f*a

theorem cyclic_spin_phase_current (x y : Int) :
    cyclicSpinCurrent (x,x,y) (y,x,x) = (x-y)*(x-y) ∧
    cyclicSpinCurrent (x,x,y) (x,y,x) = -((x-y)*(x-y)) := by
  unfold cyclicSpinCurrent; constructor <;> grind

/-- Refining each share of a recurrent word leaves a recurrent word at every
    depth. A stability cutoff needs a release rule at the port. -/
theorem nested_return_all_depths (k p n : Nat) (hk : 0 < k) (hp : 0 < p) :
    0 < k*p ∧ ((n % (k*p) = 0) ↔ k*p ∣ n) ∧ k*p / k = p := by
  exact ⟨Nat.mul_pos hk hp, Nat.dvd_iff_mod_eq_zero.symm, Nat.mul_div_cancel_left p hk⟩

/-- Number of occupied pairs at the actual port before each successful handoff. -/
def branchPortDebts (v h : Int) : List Int → List Nat
  | [] => []
  | impulse::tail => h.natAbs :: branchPortDebts (v+impulse) (h-v-(v+impulse)) tail

theorem conjugate_branch_port_debts (xs : List Int) (v h : Int) :
    branchPortDebts (-v) (-h) (xs.map (· * (-1))) = branchPortDebts v h xs := by
  induction xs generalizing v h with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.map_cons, branchPortDebts, Int.natAbs_neg]
    rw [show -v+i * (-1) = -(v+i) by omega,
        show -h- -v- -(v+i) = -(h-v-(v+i)) by omega, ih]

def branchCascadeWord (depth : Nat) : List Int :=
  ([-1,1,1,-1] : List Int).flatMap fun impulse => List.replicate depth impulse

theorem branch_retention_at_cascade_return :
    let pairs := branchPortDebts 0 0 (branchCascadeWord 24)
    pairs.length = 96 ∧ (pairs.filter (· != 0)).length = 95 ∧ pairs.sum = 55296 := by
  decide +kernel

end Distinguishability
