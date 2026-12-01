import Distinguishability.Foundations
import Distinguishability.CollectiveTransitionAndHistoryMonoid

namespace Distinguishability

/-- All reachable states occur within a finite prefix. The bound is local to the orbit. -/
def FiniteReach {S : Type} (step : S → S) (s : S) : Prop :=
  ∃ k, ∀ n, ∃ j, j < k ∧ advance step j s = advance step n s

theorem pure_return_iff_finite_reach_and_injective (step : S → S) :
    (∀ s, ∃ p, 0 < p ∧ advance step p s = s) ↔
      (∀ s, FiniteReach step s) ∧ (∀ a b, step a = step b → a = b) := by
  constructor
  · intro returns
    constructor
    · intro s
      obtain ⟨p, hp, closed⟩ := returns s
      refine ⟨p, fun n => ⟨n % p, Nat.mod_lt n hp, ?_⟩⟩
      have h := periodic_remainder step s p (n / p) (n % p) closed
      rw [Nat.mul_comm (n / p) p, Nat.div_add_mod] at h
      exact h.symm
    · intro a b hab
      obtain ⟨p, hp, ha⟩ := returns a
      obtain ⟨q, hq, hb⟩ := returns b
      have hpos := Nat.mul_pos hp hq
      have h := congrArg (advance step (p*q-1)) hab
      change advance step (p*q-1) (advance step 1 a) =
        advance step (p*q-1) (advance step 1 b) at h
      rw [← advance_add, ← advance_add, show 1 + (p*q-1) = p*q by omega,
        periodic_return step b q hb p, Nat.mul_comm p q, periodic_return step a p ha q] at h
      exact h
  · rintro ⟨finite, inj⟩ s
    obtain ⟨k, covers⟩ := finite s
    obtain ⟨j, hj, hit⟩ := covers k
    exact ⟨k-j, by omega, recurrent_injective_returns_to_origin step inj s j (k-j)
      (by rw [show k-j+j = k by omega]; exact hit.symm)⟩

theorem shift_has_no_pure_return (s n : Nat) :
    advance Nat.succ n s = s + n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [advance, ih, Nat.add_assoc]

def tailStep (i : Fin 3) : Fin 3 := if i = 1 then 2 else 1

theorem finite_tail_loses_origin (n : Nat) :
    tailStep 0 = tailStep 2 ∧ advance tailStep (n+1) 0 ≠ 0 := by
  refine ⟨rfl, ?_⟩
  change (if advance tailStep n 0 = 1 then (2 : Fin 3) else 1) ≠ 0
  split <;> decide

theorem two_sheet_return_witness (s : Bool) : advance Bool.not 2 s = s := by cases s <;> rfl

theorem infinite_shift_counterexample :
    (∀ a b : Nat, a.succ = b.succ → a = b) ∧ ¬ FiniteReach Nat.succ 0 := by
  refine ⟨fun _ _ h => Nat.succ.inj h, ?_⟩
  rintro ⟨k, cover⟩
  obtain ⟨j, hj, eq⟩ := cover k
  simp only [shift_has_no_pure_return, Nat.zero_add] at eq
  omega

theorem finite_tail_reachable (s : Fin 3) : FiniteReach tailStep s := by
  refine ⟨3, fun n => ?_⟩
  have h : ∀ t : Fin 3, ∃ j, j < 3 ∧ advance tailStep j s = t ∨
      (∀ k, advance tailStep k s ≠ t) := by
    intro t
    match s, t with
    | ⟨0,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ => exact ⟨0, Or.inl ⟨by decide,rfl⟩⟩
    | ⟨0,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨1,_⟩ => exact ⟨1, Or.inl ⟨by decide,rfl⟩⟩
    | ⟨0,_⟩, ⟨2,_⟩ => exact ⟨2, Or.inl ⟨by decide,rfl⟩⟩
    | ⟨1,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨0,_⟩ =>
        refine ⟨0, Or.inr (fun k => ?_)⟩
        cases k with
        | zero => exact fun h => Nat.noConfusion (congrArg Fin.val h)
        | succ k =>
          simp only [advance, tailStep]
          split <;> exact fun h => Nat.noConfusion (congrArg Fin.val h)
  obtain ⟨j, hit | miss⟩ := h (advance tailStep n s)
  · exact ⟨j,hit⟩
  · exact False.elim (miss n rfl)

/-- The two arcs are measured with the relative phase operation of the foundation. -/
def phaseDistance (N a b : Nat) : Nat := min (modPhaseDiff N a b) (modPhaseDiff N b a)

theorem phase_distance_origin (N a b d : Nat) (h : 0 < N) :
    phaseDistance N (a+d) (b+d) = phaseDistance N a b := by
  simp only [phaseDistance, internal_rigidity_under_external_rotation _ _ _ _ h]

theorem phase_distance_symm (N a b : Nat) :
    phaseDistance N a b = phaseDistance N b a := Nat.min_comm _ _

theorem phase_arc_in_range {N a b : Nat} (ha : a < N) (hb : b < N) :
    modPhaseDiff N b a = if a ≤ b then b-a else N+b-a := by
  rw [modPhaseDiff, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  split
  · rw [add_sub_mod_wrap _ _ (by omega) (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem phase_distance_zero_iff {N : Nat} (a b : Fin N) :
    phaseDistance N a.val b.val = 0 ↔ a = b := by
  have ha := a.isLt
  have hb := b.isLt
  rw [phaseDistance, phase_arc_in_range hb ha, phase_arc_in_range ha hb, ← Fin.val_inj]
  split <;> split <;> omega

theorem phase_distance_triangle {N : Nat} (a b c : Fin N) :
    phaseDistance N a.val c.val ≤ phaseDistance N a.val b.val + phaseDistance N b.val c.val := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  simp only [phaseDistance, phase_arc_in_range ha hb, phase_arc_in_range hb ha,
    phase_arc_in_range hb hc, phase_arc_in_range hc hb, phase_arc_in_range ha hc,
    phase_arc_in_range hc ha]
  repeat' split <;> try omega
  all_goals omega

/-- On a full directed ring both residents in the first nontrivial swap would
    have to take one another's designated forward edges. -/
theorem directed_ring_forbids_first_swap {k : Nat} (hk : 3 ≤ k) (a b : Fin k) :
    ¬ (ringSuccVal k a.val = b.val ∧ ringSuccVal k b.val = a.val) := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [ringSuccVal]
  split <;> split <;> omega

theorem two_ring_allows_swap : ringSuccVal 2 0 = 1 ∧ ringSuccVal 2 1 = 0 := by decide

theorem stroboscopic_readings (N : Nat) (hN : 2 ≤ N) :
    (∀ n : Nat, n % 1 = 0) ∧ (1 % 2 = (2-1 : Nat) % 2) ∧
    ((1 % N ≠ (N-1) % N) ↔ 3 ≤ N) := by
  exact ⟨Nat.mod_one, direction_indistinguishable_at_two, direction_distinguishable_iff_ge_three N hN⟩

/-- Every noncentral step returns in the quotient after two steps and in the
    full state after four. No magnetic field or magnetic moment enters this result. -/
theorem spinor_periods_four_and_two (s a b : Bool) (live : a || b = true) :
    let u : Q8 := (s,a,b)
    q8Mul u u = q8MinusZero ∧ q8MinusZero ≠ q8PlusZero ∧
    q8Mul (q8Mul u u) (q8Mul u u) = q8PlusZero := by
  cases a <;> cases b <;> cases s <;> first | contradiction | decide

/-- Use commutation with the propagation arm to read the transverse axes.
    Projecting out the central sheet leaves exactly two channel classes. -/
def transverseAxes (arm : Q8) : List (Bool × Bool) :=
  ([false,true].flatMap fun a => [false,true].map fun b => (a,b)).filter fun axis =>
    q8Mul arm (false,axis) != q8Mul (false,axis) arm

theorem two_transverse_axis_classes (s a b : Bool) (live : a || b = true) :
    (transverseAxes (s,a,b)).length = 2 ∧
      transverseAxes (!s,a,b) = transverseAxes (s,a,b) ∧ (a,b) ∉ transverseAxes (s,a,b) := by
  cases a <;> cases b <;> cases s <;> first | contradiction | decide

theorem central_step_has_no_transverse_axis (s : Bool) :
    transverseAxes (s,false,false) = [] := by cases s <;> decide

theorem finite_two_phase_image {p q : Nat} (read : Fin p → Fin q → A) :
    ∃ support : List A, support.length = p*q ∧ ∀ i j, read i j ∈ support := by
  let xs := (List.finRange p).flatMap (fun i => (List.finRange q).map (read i))
  refine ⟨xs, ?_, ?_⟩
  · have len : ∀ is : List (Fin p),
        (is.flatMap fun i => (List.finRange q).map (read i)).length = is.length*q := by
        intro is
        induction is with
        | nil => simp
        | cons i rest ih => simp [ih, Nat.add_mul, Nat.add_comm]
    simpa [xs] using len (List.finRange p)
  · intro i j
    exact List.mem_flatMap.mpr ⟨i,(finRange_nodup_and_mem p).2 i,
      List.mem_map.mpr ⟨j,(finRange_nodup_and_mem q).2 j,rfl⟩⟩

/-- Two finite clocks can look stationary to an arbitrarily slow strobe. -/
theorem arbitrarily_slow_joint_alias (p q bound : Nat) (hp : 0 < p) (hq : 0 < q) :
    ∃ stride, bound < stride ∧ ∀ n a b,
      (a+n*stride)%p = a%p ∧ (b+n*stride)%q = b%q := by
  let stride := (bound+1)*Nat.lcm p q
  have hl := Nat.lcm_pos hp hq
  have ge := Nat.mul_le_mul_left (bound+1) (show 1 ≤ Nat.lcm p q by omega)
  have d : Nat.lcm p q ∣ stride := Nat.dvd_mul_left _ _
  refine ⟨stride, by simpa [stride] using (show bound < (bound+1)*Nat.lcm p q by omega), ?_⟩
  intro n a b
  have dp := Nat.dvd_trans (Nat.dvd_lcm_left p q) (Nat.dvd_trans d (Nat.dvd_mul_left stride n))
  have dq := Nat.dvd_trans (Nat.dvd_lcm_right p q) (Nat.dvd_trans d (Nat.dvd_mul_left stride n))
  simp [Nat.add_mod, Nat.mod_eq_zero_of_dvd dp, Nat.mod_eq_zero_of_dvd dq]

theorem memory_congruence_nested (m : System S I O) (s t : S) (h : FutureEq m s t)
    (w : List I) : FutureEq m (run m.step s w) (run m.step t w) := by
  induction w generalizing s t with
  | nil => exact h
  | cons i rest ih => exact ih _ _ (future_step m h i)

def swapContactEnds (x : (Bool × Bool) × (Bool × Bool)) :
    (Bool × Bool) × (Bool × Bool) := ((x.1.1,x.2.2),(x.2.1,x.1.2))

theorem endpoint_exchange_involution (x : (Bool × Bool) × (Bool × Bool)) :
    swapContactEnds (swapContactEnds x) = x := rfl

theorem opposed_loops_to_half_turns (s : Bool) :
    swapContactEnds ((s,s),(!s,!s)) = ((s,!s),(!s,s)) ∧ s ≠ !s := by cases s <;> decide

/-- The determinant of the two occupation columns changes sign on exchange. -/
def sheetSign (a b : Bool) : Int :=
  if a = b then 0 else if a then -1 else 1

theorem two_sheet_exclusion (a b : Bool) :
    sheetSign a b = -sheetSign b a ∧ (sheetSign a b ≠ 0 ↔ b = !a) := by
  cases a <;> cases b <;> decide

theorem sheet_occupancy_saturation (xs : List Bool)
    (fits : xs.Pairwise (fun a b => sheetSign a b ≠ 0)) : xs.length ≤ 2 := by
  have unique : xs.Nodup := fits.imp (by intro a b h; cases a <;> cases b <;> simp_all [sheetSign])
  exact nodup_subset_length_le xs [false,true] unique (by decide)
    (fun a _ => by cases a <;> decide)

theorem both_sheets_fit_but_repeated_sheet_does_not :
    sheetSign false true ≠ 0 ∧ sheetSign true false ≠ 0 ∧ sheetSign false false = 0 := by decide

theorem alternating_three_sheets_vanish (F : Bool → Bool → Bool → Int)
    (swapAB : ∀ a b c, F a b c = -F b a c)
    (swapBC : ∀ a b c, F a b c = -F a c b) (a b c : Bool) : F a b c = 0 := by
  have ab := swapAB a b c
  have bc := swapBC a b c
  have ac := swapAB a c b
  cases a <;> cases b <;> cases c <;> omega

theorem symmetric_same_sheet_copies (n : Nat) (s : Bool) :
    (List.replicate n (s,s)).length = n ∧
    (List.replicate n (s,s)).reverse = List.replicate n (s,s) := by simp

theorem two_port_balance (u v : Int) :
    2*(u*u+v*v) = (u+v)*(u+v)+(u-v)*(u-v) := by grind

theorem linear_magnitude_fails_balance :
    (1+1 : Nat) + (1-1) ≠ 2*(1+1) := by decide

theorem quadratic_two_port_normalization (u v : Rat) (live : u*u+v*v ≠ 0) :
    (u+v)^2/(2*(u*u+v*v)) + (u-v)^2/(2*(u*u+v*v)) = 1 := by
  have h : 2*(u*u+v*v) ≠ 0 := by grind
  have := Rat.div_mul_cancel (a := (u+v)^2) h
  have := Rat.div_mul_cancel (a := (u-v)^2) h
  grind

/-- Testing conservation against a unit input already fixes the response on
    every integer magnitude, up to the weight assigned to one visit. -/
theorem balanced_weight_is_square (w : Nat → Int) (empty : w 0 = 0)
    (mix : ∀ n, w (n+2) + w n = 2*(w (n+1)+w 1)) (n : Nat) :
    w n = (n : Int)*(n : Int)*w 1 := by
  suffices both : w n = (n : Int)*n*w 1 ∧ w (n+1) = ((n : Int)+1)*((n : Int)+1)*w 1 from both.1
  induction n with
  | zero => simp [empty]
  | succ n ih =>
    obtain ⟨h0,h1⟩ := ih
    have h2 := mix n
    push_cast
    exact ⟨h1, by grind⟩

def twoPortSupport (u v : Int) : Nat := (if u = 0 then 0 else 1) + (if v = 0 then 0 else 1)

theorem half_turn_support_uncertainty (u v : Int) (live : u ≠ 0 ∨ v ≠ 0) :
    2 ≤ twoPortSupport u v * twoPortSupport (u+v) (u-v) := by
  simp only [twoPortSupport]
  split <;> split <;> split <;> split <;> omega

theorem support_bound_sharp : twoPortSupport 1 0 * twoPortSupport (1+0) (1-0) = 2 ∧
    twoPortSupport 1 1 * twoPortSupport (1+1) (1-1) = 2 := by decide

/-- Distinguishable positive harmonics whose individual width fits in a turn.
    A positive width is measured in the same integer shares as the turn. -/
def resolvedModeSum : Nat → Nat
  | 0 => 0
  | k+1 => resolvedModeSum k + (k+1)

theorem resolved_mode_sum_exact (k : Nat) : 2*resolvedModeSum k = k*(k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [resolvedModeSum]; grind

theorem finite_aperture_modes (period width : Nat) (hw : 0 < width) (k : Nat) :
    (k*width ≤ period ↔ k ≤ period / width) ∧
    2*resolvedModeSum (period/width) = (period/width)*(period/width+1) := by
  exact ⟨(Nat.le_div_iff_mul_le hw).symm, resolved_mode_sum_exact _⟩

theorem no_uniform_mode_bound (limit : Nat) :
    ∃ k, limit < resolvedModeSum k := by
  exact ⟨limit+1, by simp only [resolvedModeSum]; omega⟩

end Distinguishability
