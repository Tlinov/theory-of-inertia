import Distinguishability.PeriodBody

namespace Distinguishability

/- Conservation alone permits identity. With exactly two distinct roles and
   a nontrivial bijective change, their exchange is the only possibility. -/
theorem two_role_nontrivial_exchange (f : Bool → Bool)
    (injective : ∀ a b, f a = f b → a = b)
    (changed : ∃ a, f a ≠ a) : ∀ a, f a = !a := by
  have different : f false ≠ f true := by
    intro h
    have bad := injective false true h
    cases bad
  rcases changed with ⟨w, hw⟩
  cases h₀ : f false <;> cases h₁ : f true <;> cases w <;>
    simp_all <;> intro a <;> cases a <;> simp_all

/- A retained form preserves its internal participants. Grouping is syntax;
   every leaf performs the same incoming/resident handover. -/
inductive ReturnTree (V : Type) where
  | empty
  | slot (resident : V)
  | join (first second : ReturnTree V)
  deriving Repr

def ReturnTree.flatten : ReturnTree V → List V
  | .empty => []
  | .slot v => [v]
  | .join a b => a.flatten ++ b.flatten

def ReturnTree.arrive (incoming : V) : ReturnTree V → V × ReturnTree V
  | .empty => (incoming, .empty)
  | .slot resident => (resident, .slot incoming)
  | .join a b =>
    let left := a.arrive incoming
    let right := b.arrive left.1
    (right.1, .join left.2 right.2)

theorem relay_composition (first second : List V) (incoming : V) :
    relayResidents incoming (first ++ second) =
      let left := relayResidents incoming first
      let right := relayResidents left.1 second
      (right.1, left.2 ++ right.2) := by
  induction first generalizing incoming with
  | nil => simp [relayResidents]
  | cons x rest ih => simp [relayResidents, ih]

theorem nested_return_same_rule (form : ReturnTree V) (incoming : V) :
    ((form.arrive incoming).1, (form.arrive incoming).2.flatten) =
      relayResidents incoming form.flatten := by
  induction form generalizing incoming with
  | empty => rfl
  | slot v => rfl
  | join a b ia ib =>
    have ha := ia incoming
    have hb := ib (a.arrive incoming).1
    simp only [ReturnTree.arrive, ReturnTree.flatten, relay_composition]
    rw [← ha, ← hb]

theorem nested_return_inventory (form : ReturnTree V) (incoming : V) :
    (form.arrive incoming).2.flatten ++ [(form.arrive incoming).1] =
      incoming :: form.flatten := by
  have h := nested_return_same_rule form incoming
  have first := congrArg Prod.fst h
  have second := congrArg Prod.snd h
  change (form.arrive incoming).1 = (relayResidents incoming form.flatten).1 at first
  change (form.arrive incoming).2.flatten = (relayResidents incoming form.flatten).2 at second
  rw [first, second, relay_word_inventory]

def treeInput (form : ReturnTree V) (incoming : V) : ReturnTree V :=
  (form.arrive incoming).2

def flatInput (residents : List V) (incoming : V) : List V :=
  (relayResidents incoming residents).2

theorem scale_step_commutes (form : ReturnTree V) (incoming : V) :
    (treeInput form incoming).flatten = flatInput form.flatten incoming :=
  congrArg Prod.snd (nested_return_same_rule form incoming)

theorem scale_all_future_arrivals (form : ReturnTree V) (arrivals : List V) :
    (run treeInput form arrivals).flatten = run flatInput form.flatten arrivals := by
  induction arrivals generalizing form with
  | nil => rfl
  | cons x rest ih =>
    simp only [run, ih, scale_step_commutes]

theorem scale_regrouping_future (first second : ReturnTree V)
    (same : first.flatten = second.flatten) (arrivals : List V) :
    (run treeInput first arrivals).flatten = (run treeInput second arrivals).flatten := by
  rw [scale_all_future_arrivals, scale_all_future_arrivals, same]

/- After an exposed change the new retained form must describe the changed
   state. The old certificate cannot justify continuing through that change. -/
theorem scale_refold_after_intervention (old fresh : ReturnTree V)
    (intervene : List V → List V) (rebuilt : fresh.flatten = intervene old.flatten)
    (arrivals : List V) :
    (run treeInput fresh arrivals).flatten = run flatInput (intervene old.flatten) arrivals := by
  rw [scale_all_future_arrivals, rebuilt]

/- An interruption is an actual arriving participant inserted at a boundary.
   Prefix, intervening participation, and suffix remain ordered. -/
theorem scale_exposed_interruption (before middle after : ReturnTree V) (incoming : V) :
    (((ReturnTree.join before (.join middle after)).arrive incoming).1,
      ((ReturnTree.join before (.join middle after)).arrive incoming).2.flatten) =
      relayResidents incoming (before.flatten ++ middle.flatten ++ after.flatten) := by
  simpa [ReturnTree.flatten, List.append_assoc] using
    nested_return_same_rule (.join before (.join middle after)) incoming

def ownerRotation : List V → List V
  | [] => []
  | x :: rest => rest ++ [x]

theorem advance_first (f : S → S) (n : Nat) (s : S) :
    advance f (n+1) s = advance f n (f s) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

theorem owner_rotation_prefix (a b : List V) :
    advance ownerRotation a.length (a ++ b) = b ++ a := by
  induction a generalizing b with
  | nil => simp [advance]
  | cons x rest ih =>
    rw [List.length_cons, advance_first]
    change advance ownerRotation rest.length ((rest ++ b) ++ [x]) = b ++ x :: rest
    rw [List.append_assoc, ih]
    simp [List.append_assoc]

theorem owner_rotation_closed (owners : List V) :
    advance ownerRotation owners.length owners = owners := by
  simpa using owner_rotation_prefix owners []

def returnRoster (state : V × List V) : List V := state.2.reverse ++ [state.1]

def relayRound (state : V × List V) : V × List V := relayResidents state.1 state.2

theorem relay_round_roster (state : V × List V) :
    returnRoster (relayRound state) = ownerRotation (returnRoster state) := by
  have h := congrArg List.reverse (relay_word_inventory state.2 state.1)
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append] at h
  unfold returnRoster relayRound
  rw [← h]
  rfl

theorem return_roster_injective (s t : V × List V) (same : returnRoster s = returnRoster t) : s = t := by
  have h := congrArg List.reverse same
  simp [returnRoster] at h
  exact Prod.ext h.1 h.2

theorem relay_rounds_roster (state : V × List V) (n : Nat) :
    returnRoster (advance relayRound n state) = advance ownerRotation n (returnRoster state) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [advance, relay_round_roster, ih]

theorem full_tagged_return (state : V × List V) :
    advance relayRound (state.2.length+1) state = state := by
  apply return_roster_injective
  rw [relay_rounds_roster]
  have len : (returnRoster state).length = state.2.length+1 := by simp [returnRoster]
  rw [← len, owner_rotation_closed]

theorem full_tagged_returns_fold (state : V × List V) (count : Nat) :
    advance relayRound (count * (state.2.length+1)) state = state :=
  periodic_return relayRound state (state.2.length+1) (full_tagged_return state) count

end Distinguishability
