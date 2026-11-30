import Std

/- Semantic proof of the capacity obstruction. No claim about all SAT inputs. -/
namespace Capacity

theorem existential_resolution (a b : Bool) :
    (∃ v : Bool, ((v || a) && (!v || b)) = true) ↔ (a || b) = true := by
  cases a <;> cases b <;> decide

theorem resolution_witness (a b : Bool) (resolvent : (a || b) = true) :
    (((!a) || a) && (!(!a) || b)) = true := by
  cases a <;> cases b <;> simp_all

theorem finite_injection_bound (f : Fin n → Fin m)
    (injective : ∀ i j, f i = f j → i = j) : n ≤ m := by
  have distinct : ((List.finRange n).map f).Nodup :=
    (List.nodup_finRange n).map f (by
      intro i j different same
      exact different (injective i j same))
  have included : (List.finRange n).map f ⊆ List.finRange m := by
    intro x _
    exact List.mem_finRange x
  have bound := distinct.length_le_of_subset included
  simpa using bound

/- Each requirement selects a true variable. Disjoint requirements cannot
   select the same variable. Two distinct true variables cannot share a slot. -/
theorem choices_injective
    (row : Fin n → V → Prop) (slot : V → Fin m)
    (state : V → Bool) (pick : Fin n → V)
    (belongs : ∀ i, row i (pick i))
    (disjoint : ∀ i j v, row i v → row j v → i = j)
    (chosen : ∀ i, state (pick i) = true)
    (exclusive : ∀ v w, v ≠ w → slot v = slot w →
      state v = true → state w = true → False) :
    ∀ i j, slot (pick i) = slot (pick j) → i = j := by
  intro i j sameSlot
  by_cases sameVariable : pick i = pick j
  · apply disjoint i j (pick i) (belongs i)
    simpa only [sameVariable] using belongs j
  · exact False.elim (exclusive (pick i) (pick j) sameVariable sameSlot (chosen i) (chosen j))

theorem hall_obstruction
    (row : Fin n → V → Prop) (slot : V → Fin m)
    (state : V → Bool) (pick : Fin n → V)
    (belongs : ∀ i, row i (pick i))
    (disjoint : ∀ i j v, row i v → row j v → i = j)
    (chosen : ∀ i, state (pick i) = true)
    (exclusive : ∀ v w, v ≠ w → slot v = slot w →
      state v = true → state w = true → False)
    (deficit : m < n) : False := by
  have injective := choices_injective row slot state pick belongs disjoint chosen exclusive
  have bound := finite_injection_bound (fun i => slot (pick i)) injective
  omega

#print axioms existential_resolution
#print axioms resolution_witness
#print axioms finite_injection_bound
#print axioms choices_injective
#print axioms hall_obstruction
end Capacity
