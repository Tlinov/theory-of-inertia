import Distinguishability.RadialReturns

namespace Distinguishability

structure ReturnPort where
  give : Fin 4
  receive : Fin 4
  distinct : give ≠ receive

def ReturnPort.vector (p : ReturnPort) := portInventory p.give p.receive

def endpointReturns (a b c d : Fin 4) : Nat :=
  (if a≠c then 1 else 0) + (if b≠d then 1 else 0) +
  (if a=d then 1 else 0) + (if b=c then 1 else 0)

theorem endpoint_returns_are_unshared : ∀ a b c d : Fin 4, a≠b → c≠d →
    (endpointReturns a b c d : Int) =
      2-contactDot (portInventory a b) (portInventory c d) := by decide

def returnOrbitLength (p : ContactFour) (word : List ContactFour) : Int :=
  match word with
  | [] => 0
  | q::rest => 2-contactDot p q + returnOrbitLength p rest

theorem orbit_length_from_owned_word (p : ContactFour) (word : List ContactFour) :
    returnOrbitLength p word = 2*(word.length:Int)-contactDot p (spatialWordInventory word) := by
  induction word with
  | nil => simp [returnOrbitLength,spatialWordInventory,contactDot]
  | cons q rest ih =>
    simp only [returnOrbitLength,spatialWordInventory,List.length_cons,Int.natCast_add,Int.natCast_one,ih]
    simp only [contactDot,contactAdd]
    grind

def allReturnOrbits (word : List ContactFour) : Int :=
  (word.map (fun p => returnOrbitLength p word)).sum

theorem sum_orbit_dot (p : ContactFour) (word : List ContactFour) :
    (word.map (fun q => contactDot q p)).sum = contactDot (spatialWordInventory word) p := by
  induction word with
  | nil => simp [spatialWordInventory,contactDot]
  | cons q rest ih =>
    simp only [List.map_cons,List.sum_cons,spatialWordInventory,ih]
    simp only [contactDot,contactAdd]
    grind

theorem sum_affine_dot (p : ContactFour) (c : Int) (word : List ContactFour) :
    (word.map (fun q => c-contactDot q p)).sum =
      c*(word.length:Int)-contactDot (spatialWordInventory word) p := by
  induction word with
  | nil => simp [spatialWordInventory,contactDot]
  | cons q rest ih =>
    simp only [List.map_cons,List.sum_cons,spatialWordInventory,List.length_cons,
      Int.natCast_add,Int.natCast_one,ih]
    simp only [contactDot,contactAdd]
    grind

theorem sum_orbit_lengths (word : List ContactFour) :
    allReturnOrbits word = 2*(word.length:Int)*(word.length:Int) -
      contactDot (spatialWordInventory word) (spatialWordInventory word) := by
  unfold allReturnOrbits
  simp only [orbit_length_from_owned_word]
  exact sum_affine_dot (spatialWordInventory word) (2*(word.length:Int)) word

theorem all_orbits_twice_retention (word : List ContactFour)
    (unit : ∀ p ∈ word, contactDot p p=2) :
    allReturnOrbits word = 2*spatialWordReturns word := by
  rw [sum_orbit_lengths]
  exact spatial_word_rest_identity word unit

theorem parallel_continuation_adds_no_encounter (p : ReturnPort) :
    endpointReturns p.give p.receive p.give p.receive = 0 := by
  simp [endpointReturns,p.distinct,Ne.symm p.distinct]

theorem opposed_pair_adds_four : ∀ a b c d : Fin 4, a≠b → c≠d →
    endpointReturns a b c d + endpointReturns a b d c = 4 := by decide

theorem rest_orbit_is_twice_word (p : ContactFour) (word : List ContactFour)
    (rest : spatialWordInventory word = ⟨0,0,0,0⟩) :
    returnOrbitLength p word = 2*(word.length:Int) := by
  rw [orbit_length_from_owned_word, rest]
  simp [contactDot]

theorem rest_retention_is_word_square (word : List ContactFour)
    (unit : ∀ p ∈ word, contactDot p p=2)
    (rest : spatialWordInventory word = ⟨0,0,0,0⟩) :
    spatialWordReturns word = (word.length:Int)*(word.length:Int) := by
  have h := spatial_word_rest_identity word unit
  rw [rest] at h
  simp only [contactDot] at h
  grind

theorem rest_root_is_word_length (word : List ContactFour)
    (unit : ∀ p ∈ word, contactDot p p=2)
    (rest : spatialWordInventory word = ⟨0,0,0,0⟩)
    (root : Int) (nonnegative : 0≤root)
    (square : root*root=spatialWordReturns word) :
    root=(word.length:Int) := by
  have h := rest_retention_is_word_square word unit rest
  have hn : 0≤(word.length:Int) := Int.natCast_nonneg word.length
  have factors : (root-(word.length:Int))*(root+(word.length:Int))=0 := by grind
  rcases Int.mul_eq_zero.mp factors with left | right <;> omega

/- One required incidence is two exchanges of tagged owners. The reached
   state after its first exchange is an unfinished half-return. -/
def returnHandover (s : α × α) : α × α := (s.2,s.1)

theorem incidence_two_halves_restore (s : α × α) :
    returnHandover (returnHandover s) = s := by cases s; rfl

theorem incidence_handover_conserves (s : α × α) :
    [s.1,s.2].Perm [(returnHandover s).1,(returnHandover s).2] := by
  exact List.Perm.swap _ _ []

theorem extend_cut_preserves_prefix (done pending added : List α) :
    done ++ (pending ++ added) = (done ++ pending) ++ added := by simp

theorem release_cut_preserves_obligations (done nearby remote : List α) :
    (done ++ nearby ++ remote).Perm (done ++ remote ++ nearby) := by
  simpa only [List.append_assoc] using (List.perm_append_comm (l₁:=nearby) (l₂:=remote)).append_left done

def handoverBatch : Nat → α × α → α × α
  | 0, s => s
  | n+1, s => returnHandover (handoverBatch n s)

theorem even_handover_batch (s : α × α) (n : Nat) :
    handoverBatch (2*n) s = s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ]
    simp [handoverBatch,ih,incidence_two_halves_restore]

theorem odd_handover_batch_keeps_cut (s : α × α) (n : Nat) :
    handoverBatch (2*n+1) s = returnHandover s := by
  simp [handoverBatch,even_handover_batch]

/- Every additive owner weight survives handover. This property alone
   leaves the choice of energy unit and clock calibration undetermined. -/
theorem exchange_additive_balance (weight : α → Int) (s : α × α) :
    weight s.1 + weight s.2 = weight (returnHandover s).1 + weight (returnHandover s).2 := by
  simp [returnHandover,Int.add_comm]

/- A positive count independent of the chosen observer cannot be called
   energy while momentum units are fixed and only the velocity clock changes.
   This is a calibration obstruction, not a claim about physical relativity. -/
theorem fixed_count_needs_energy_clock_calibration (e m c : Int) (positive : 0<e) :
    ¬ (e=m*c*c ∧ 2*e=m*(2*c)*(2*c)) := by
  intro h
  grind

end Distinguishability
