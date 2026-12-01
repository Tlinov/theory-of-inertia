import Distinguishability.QuantumFromPeriods

namespace Distinguishability

/-- Coefficients of the regular radial polynomial after extracting the
    leading radial power and the decaying exponential in the Coulomb equation. -/
def coulombCoefficient (level : Rat) (l : Nat) : Nat → Rat
  | 0 => 1
  | j+1 => (((j:Rat)+l+1-level)*coulombCoefficient level l j) /
      (((j:Rat)+1)*(j+2*(l:Rat)+2))

theorem coulomb_radial_stops_iff (level : Rat) (l j : Nat)
    (live : coulombCoefficient level l j ≠ 0) :
    coulombCoefficient level l (j+1) = 0 ↔ level = (j:Rat)+l+1 := by
  have hj : (0:Rat) ≤ j := by exact_mod_cast Nat.zero_le j
  have hl : (0:Rat) ≤ l := by exact_mod_cast Nat.zero_le l
  have den := Rat.mul_pos (show (0:Rat) < j+1 by grind) (show (0:Rat) < j+2*(l:Rat)+2 by grind)
  have cut := Rat.div_mul_cancel (a := (((j:Rat)+l+1-level)*coulombCoefficient level l j))
    (Rat.ne_of_gt den)
  simp only [coulombCoefficient]
  constructor
  · intro h
    rw [h] at cut
    have hz : ((j:Rat)+l+1-level)*coulombCoefficient level l j = 0 := by grind
    rcases Rat.mul_eq_zero.mp hz with h | h <;> grind
  · intro h
    rw [h, Rat.div_def]; grind

theorem coulomb_radial_live_through_degree (r l j : Nat) (inside : j ≤ r) :
    coulombCoefficient ((r:Rat)+l+1) l j ≠ 0 := by
  induction j with
  | zero => change (1:Rat) ≠ 0; decide
  | succ j ih =>
    intro h
    have endAt := (coulomb_radial_stops_iff ((r:Rat)+l+1) l j (ih (by omega))).1 h
    have hr : (j:Rat) < r := by exact_mod_cast (show j < r by omega)
    grind

theorem coulomb_radial_zero_tail (r l extra : Nat) :
    coulombCoefficient ((r:Rat)+l+1) l (r+1+extra) = 0 := by
  induction extra with
  | zero =>
    exact (coulomb_radial_stops_iff _ l r (coulomb_radial_live_through_degree r l r (by omega))).2 rfl
  | succ extra ih =>
    change coulombCoefficient _ l ((r+1+extra)+1) = 0
    rw [coulombCoefficient, ih, Rat.mul_zero, Rat.div_def, Rat.zero_mul]

/-- Leading coefficient of the regular angular polynomial after factoring out
    the polar endpoint behavior. The order t is the magnitude of the signed
    azimuthal turn. The coefficient below is the physical equation's residual. -/
def polarTopFactor (l t j : Nat) : Int :=
  ((j:Int)+t-l)*(j+t+(l:Int)+1)

theorem polar_polynomial_degree (l t j : Nat) :
    polarTopFactor l t j = 0 ↔ j+t=l := by
  unfold polarTopFactor
  rw [Int.mul_eq_zero]
  omega

/-- The j-th angular coefficient determines the one two powers higher.
    Starting at the top, both parities are fixed by their top boundary data. -/
theorem polar_lower_step_unique (l t j : Nat) (below : j+t < l) (next : Rat) :
    ∃ c : Rat, (polarTopFactor l t j : Rat)*c = ((j:Rat)+1)*(j+2)*next ∧
      ∀ y : Rat, (polarTopFactor l t j : Rat)*y = ((j:Rat)+1)*(j+2)*next → y=c := by
  have hn : (polarTopFactor l t j : Rat) ≠ 0 := by
    exact_mod_cast (show polarTopFactor l t j ≠ 0 by rw [Ne, polar_polynomial_degree]; omega)
  let a := ((j:Rat)+1)*(j+2)*next
  have h := Rat.div_mul_cancel (a := a) hn
  refine ⟨a / (polarTopFactor l t j : Rat), ?_, ?_⟩
  · change (polarTopFactor l t j : Rat) * _ = a
    rw [Rat.mul_comm]; exact h
  · intro y hy
    change (polarTopFactor l t j : Rat)*y = a at hy
    have z : (polarTopFactor l t j : Rat)*(y-a / (polarTopFactor l t j : Rat)) = 0 := by grind
    rcases Rat.mul_eq_zero.mp z with h | h <;> grind

/-- Distance below the leading monomial, for the regular angular polynomial
    normalized to a leading coefficient of one. -/
def polarDescent (t degree : Nat) : Nat → Rat
  | 0 => 1
  | 1 => 0
  | d+2 =>
    let j := degree-(d+2)
    ((j:Rat)+1)*(j+2)*polarDescent t degree d / (polarTopFactor (degree+t) t j : Rat)

def polarCoefficient (t degree j : Nat) : Rat :=
  if j ≤ degree then polarDescent t degree (degree-j) else 0

theorem polar_polynomial_solves_equation (t k j : Nat) :
    (polarTopFactor (k+t) t j : Rat)*polarCoefficient t k j =
      ((j:Rat)+1)*(j+2)*polarCoefficient t k (j+2) := by
  by_cases above : k < j
  · simp [polarCoefficient, show ¬ j ≤ k by omega, show ¬ j+2 ≤ k by omega]
  by_cases top : j=k
  · subst j
    rw [(polar_polynomial_degree (k+t) t k).2 rfl]
    simp [polarCoefficient, show ¬ k+2 ≤ k by omega]
  by_cases last : j+1=k
  · have one : k-j=1 := by omega
    simp [polarCoefficient, show j ≤ k by omega, one, polarDescent, show ¬ j+2 ≤ k by omega]
  have fit : j+2 ≤ k := by omega
  have two : k-j=(k-(j+2))+2 := by omega
  have idx : k-(k-(j+2)+2)=j := by omega
  have hn : (polarTopFactor (k+t) t j : Rat) ≠ 0 := by
    exact_mod_cast (show polarTopFactor (k+t) t j ≠ 0 by rw [Ne, polar_polynomial_degree]; omega)
  simp only [polarCoefficient, ite_eq_left (show j ≤ k by omega), ite_eq_left fit, two,
    polarDescent, idx]
  rw [Rat.mul_comm (polarTopFactor _ _ _ : Rat)]
  exact Rat.div_mul_cancel hn

theorem polar_leading_coefficient (t k : Nat) : polarCoefficient t k k = 1 := by
  simp [polarCoefficient, polarDescent]

/-- The upper edge and right edge of each square supply every signed m once. -/
def angularAddress (l : Nat) (m : Int) : Nat × Nat :=
  if 0 ≤ m then (l, l-m.toNat) else (l-(-m).toNat,l)

def readAngularAddress (i j : Nat) : Nat × Int := (max i j, (i:Int)-j)

theorem angular_address_recovers_mode (l : Nat) (m : Int) (lo : -(l:Int) ≤ m) (hi : m ≤ l) :
    readAngularAddress (angularAddress l m).1 (angularAddress l m).2 = (l,m) := by
  unfold angularAddress readAngularAddress
  split <;> simp only [Prod.mk.injEq] <;> omega

theorem angular_address_recovers_square (i j : Nat) :
    angularAddress (readAngularAddress i j).1 (readAngularAddress i j).2 = (i,j) := by
  unfold angularAddress readAngularAddress
  split <;> simp only [Prod.mk.injEq] <;> omega

theorem square_edge_selects_radial_return (n i j : Nat) (hi : i < n) (hj : j < n) :
    let l := (readAngularAddress i j).1
    let m := (readAngularAddress i j).2;
    -(l:Int) ≤ m ∧ m ≤ l ∧ ∃ r : Nat, r+l+1=n ∧ ∀ s, s+l+1=n → s=r := by
  dsimp only [readAngularAddress]
  refine ⟨by omega, by omega, n-1-max i j, by omega, ?_⟩
  intro r hr; omega

def angularTurns : Nat → List Int
  | 0 => [0]
  | l+1 => ((l:Int)+1) :: (-((l:Int)+1)) :: angularTurns l

theorem angular_turns_range (l : Nat) (m : Int) :
    m ∈ angularTurns l ↔ -(l:Int) ≤ m ∧ m ≤ l := by
  induction l with
  | zero => simp [angularTurns]; omega
  | succ l ih => simp only [angularTurns, List.mem_cons, ih]; omega

theorem angular_turns_multiplicity (l : Nat) :
    (angularTurns l).Nodup ∧ (angularTurns l).length = 2*l+1 := by
  induction l with
  | zero => decide
  | succ l ih =>
    simp only [angularTurns, List.nodup_cons, List.mem_cons, angular_turns_range, List.length_cons]
    exact ⟨⟨by omega, by omega, ih.1⟩, by omega⟩

def orbitalCount : Nat → Nat
  | 0 => 0
  | n+1 => orbitalCount n + (angularTurns n).length

theorem odd_angular_sum (n : Nat) : orbitalCount n = n*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [orbitalCount, ih, (angular_turns_multiplicity n).2, Nat.succ_mul, Nat.mul_succ]; omega

/-- Each row contains the sheets occupied at one distinct spatial mode. -/
theorem atomic_shell_occupancy_bound (n : Nat) (rows : List (List Bool))
    (modes : rows.length = orbitalCount n)
    (distinct : ∀ row ∈ rows, row.Pairwise (fun a b => sheetSign a b ≠ 0)) :
    rows.flatten.length ≤ 2*(n*n) := by
  have bound (ss : List (List Bool)) (ok : ∀ row ∈ ss, row.Pairwise (fun a b => sheetSign a b ≠ 0)) :
      ss.flatten.length ≤ 2*ss.length := by
    induction ss with
    | nil => decide
    | cons h t ih =>
      have localBound := sheet_occupancy_saturation h (ok h (by simp))
      have tail := ih (fun row mem => ok row (by simp [mem]))
      simp only [List.flatten_cons, List.length_append, List.length_cons]
      omega
  rw [← odd_angular_sum, ← modes]
  exact bound rows distinct

theorem atomic_shell_filled_witness (n : Nat) :
    let rows := List.replicate (orbitalCount n) [false,true]
    rows.flatten.length = 2*(n*n) ∧
      ∀ row ∈ rows, row.Pairwise (fun a b => sheetSign a b ≠ 0) := by
  have fill (k : Nat) : (List.replicate k [false,true]).flatten.length = 2*k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, List.length_append, ih]
      change 2+2*k=2*(k+1); omega
  constructor
  · rw [fill, odd_angular_sum]
  · intro row mem
    have same := (List.mem_replicate.mp mem).2
    subst row; decide

theorem one_particle_shell_capacities :
    ([1,2,3,4].map fun n => 2 * orbitalCount n) = [2,8,18,32] := by decide

end Distinguishability
