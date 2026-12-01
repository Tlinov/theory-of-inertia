import Distinguishability.ScaleClosure

namespace Distinguishability

structure OrientedRelay (P V : Type) where
  incoming : V
  residents : P → V
  reached : P

def replaceResident [DecidableEq P] (residents : P → V) (site : P) (value : V) : P → V :=
  fun other => if other = site then value else residents other

theorem replace_resident_here [DecidableEq P] (residents : P → V) (site : P) (value : V) :
    replaceResident residents site value site = value := by simp [replaceResident]

theorem replace_resident_elsewhere [DecidableEq P] (residents : P → V) (site other : P)
    (value : V) (different : other ≠ site) :
    replaceResident residents site value other = residents other := by
  simp [replaceResident, different]

theorem replace_resident_restore [DecidableEq P] (residents : P → V) (site : P) (value : V) :
    replaceResident (replaceResident residents site value) site (residents site) = residents := by
  funext other
  by_cases h : other = site <;> simp [replaceResident, h]

def orientedAdvance [DecidableEq P] (side : V → Bool) (next : Bool → P → P)
    (s : OrientedRelay P V) : OrientedRelay P V :=
  ⟨s.residents s.reached, replaceResident s.residents s.reached s.incoming,
    next (side (s.residents s.reached)) s.reached⟩

def orientedRetreat [DecidableEq P] (side : V → Bool) (previous : Bool → P → P)
    (s : OrientedRelay P V) : OrientedRelay P V :=
  let site := previous (side s.incoming) s.reached
  ⟨s.residents site, replaceResident s.residents site s.incoming, site⟩

theorem oriented_departure_is_resident [DecidableEq P] (side : V → Bool)
    (next : Bool → P → P) (s : OrientedRelay P V) :
    (orientedAdvance side next s).incoming = s.residents s.reached := rfl

theorem oriented_arrival_owns_reached [DecidableEq P] (side : V → Bool)
    (next : Bool → P → P) (s : OrientedRelay P V) :
    (orientedAdvance side next s).residents s.reached = s.incoming := by
  simp [orientedAdvance, replaceResident]

theorem oriented_step_reversible [DecidableEq P] (side : V → Bool)
    (next previous : Bool → P → P) (inverse : ∀ b p, previous b (next b p) = p)
    (s : OrientedRelay P V) :
    orientedRetreat side previous (orientedAdvance side next s) = s := by
  cases s with
  | mk incoming residents reached =>
    simp [orientedAdvance, orientedRetreat, inverse, replace_resident_here, replace_resident_restore]

theorem oriented_reverse_reversible [DecidableEq P] (side : V → Bool)
    (next previous : Bool → P → P) (inverse : ∀ b p, next b (previous b p) = p)
    (s : OrientedRelay P V) :
    orientedAdvance side next (orientedRetreat side previous s) = s := by
  cases s with
  | mk incoming residents reached =>
    simp [orientedAdvance, orientedRetreat, inverse, replace_resident_here, replace_resident_restore]

theorem oriented_step_injective [DecidableEq P] (side : V → Bool)
    (next previous : Bool → P → P) (inverse : ∀ b p, previous b (next b p) = p)
    (s t : OrientedRelay P V) (same : orientedAdvance side next s = orientedAdvance side next t) : s = t := by
  have h := congrArg (orientedRetreat side previous) same
  simpa [oriented_step_reversible side next previous inverse] using h

def ownedRole (s : OrientedRelay P V) : Option P → V
  | none => s.incoming
  | some p => s.residents p

def exchangedRole [DecidableEq P] (site : P) : Option P → Option P
  | none => some site
  | some p => if p = site then none else some p

theorem exchanged_role_involution [DecidableEq P] (site : P) (role : Option P) :
    exchangedRole site (exchangedRole site role) = role := by
  cases role with
  | none => simp [exchangedRole]
  | some p => by_cases h : p = site <;> simp [exchangedRole, h]

theorem oriented_inventory_is_role_exchange [DecidableEq P] (side : V → Bool)
    (next : Bool → P → P) (s : OrientedRelay P V) (role : Option P) :
    ownedRole (orientedAdvance side next s) role = ownedRole s (exchangedRole s.reached role) := by
  cases role with
  | none => rfl
  | some p => by_cases h : p = s.reached <;> simp [ownedRole, exchangedRole, orientedAdvance, replaceResident, h]

theorem oriented_unique_ownership [DecidableEq P] (side : V → Bool)
    (next : Bool → P → P) (s : OrientedRelay P V)
    (unique : ∀ a b, ownedRole s a = ownedRole s b → a = b)
    (a b : Option P) (same : ownedRole (orientedAdvance side next s) a =
                           ownedRole (orientedAdvance side next s) b) : a = b := by
  rw [oriented_inventory_is_role_exchange, oriented_inventory_is_role_exchange] at same
  have h := congrArg (exchangedRole s.reached) (unique _ _ same)
  simpa [exchanged_role_involution] using h

theorem iterated_injective (step : S → S) (injective : ∀ a b, step a = step b → a = b)
    (n : Nat) : ∀ a b, advance step n a = advance step n b → a = b := by
  induction n with
  | zero => intro a b h; exact h
  | succ n ih => intro a b h; exact ih a b (injective _ _ h)

theorem recurrent_injective_returns_to_origin (step : S → S)
    (injective : ∀ a b, step a = step b → a = b) (s : S) (before width : Nat)
    (repeated : advance step (width+before) s = advance step before s) : advance step width s = s := by
  rw [advance_add] at repeated
  exact iterated_injective step injective before _ _ repeated

/- These claims describe actual restored values. For a composite child, an
   identity-only receipt is insufficient to establish its intrinsic recurrence. -/
theorem owned_claims_restore_organization (s t : OrientedRelay P V) (visited : P → Prop)
    (returned : ∀ p, visited p → t.residents p = s.residents p)
    (untouched : ∀ p, ¬ visited p → t.residents p = s.residents p)
    (carrier : t.incoming = s.incoming) (entry : t.reached = s.reached) : t = s := by
  have residents : t.residents = s.residents := by
    funext p
    classical
    by_cases h : visited p
    · exact returned p h
    · exact untouched p h
  cases s
  cases t
  simp_all

structure HeldChild (O P : Type) where
  owner : O
  continuations : Bool → P

def resumeChild [DecidableEq O] (held : HeldChild O P) (returned : O × Bool) : Option P :=
  if returned.1 = held.owner then some (held.continuations returned.2) else none

theorem foreign_return_cannot_resume [DecidableEq O] (held : HeldChild O P)
    (returned : O × Bool) (foreign : returned.1 ≠ held.owner) : resumeChild held returned = none := by
  simp [resumeChild, foreign]

theorem actual_return_selects_continuation [DecidableEq O] (held : HeldChild O P) (side : Bool) :
    resumeChild held (held.owner, side) = some (held.continuations side) := by simp [resumeChild]

theorem returned_side_cannot_be_preselected [DecidableEq O] (held : HeldChild O P)
    (different : held.continuations false ≠ held.continuations true) :
    resumeChild held (held.owner, false) ≠ resumeChild held (held.owner, true) := by
  simp [resumeChild, different]

theorem private_closed_return_preserves_future (step : S → S) (s : S) (width : Nat)
    (closed : advance step width s = s) (continuation : S → T) :
    continuation (advance step width s) = continuation s := by rw [closed]

end Distinguishability
