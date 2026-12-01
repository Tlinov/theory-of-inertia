import Distinguishability.Memory

namespace Distinguishability

/- Proposed concrete contact law: exchange the successors at the two reached
   ports. Addresses are labels; their arithmetic is used only to construct and
   prove this family of examples, not to choose a contact during execution. -/
def ring (n : Nat) : Action (n + 1) :=
  Vector.ofFn fun i => ⟨(i.val + 1) % (n + 1), Nat.mod_lt _ (by omega)⟩

def twoRings (left right : Nat) : Action (left + right + 2) :=
  Vector.ofFn fun i : Fin (left + right + 2) =>
    if h : i.val = left then ⟨0, by omega⟩
    else if last : i.val = left + right + 1 then ⟨left + 1, by omega⟩
    else ⟨i.val + 1, by have := i.isLt; omega⟩

def joinRings (left right : Nat) : Action (left + right + 2) :=
  (twoRings left right).swap left (left + right + 1) (by omega) (by omega)

theorem join_two_rings (left right : Nat) :
    joinRings left right = ring (left + right + 1) := by
  apply Vector.ext
  intro i hi
  apply Fin.ext
  by_cases first : i = left
  · subst i
    have ne : left + right + 1 ≠ left := by omega
    simp [joinRings, twoRings, ring, ne, Nat.mod_eq_of_lt (show left + 1 < left + right + 2 by omega)]
  · by_cases last : i = left + right + 1
    · subst i
      simp [joinRings, twoRings, ring]
    · have small : i + 1 < left + right + 2 := by omega
      simp [joinRings, twoRings, ring, first, last, Nat.mod_eq_of_lt small]

theorem ring_read (n : Nat) (i : Fin (n + 1)) :
    ((ring n)[i]).val = (i.val + 1) % (n + 1) := by simp [ring]

theorem ring_advance (n : Nat) (s : Fin (n + 1)) (k : Nat) :
    (advance (fun i => (ring n)[i]) k s).val = (s.val + k) % (n + 1) := by
  induction k with
  | zero => simp [advance, Nat.mod_eq_of_lt s.isLt]
  | succ k ih =>
    rw [advance, ring_read, ih]
    rw [Nat.mod_add_mod, Nat.add_assoc]

theorem ring_returns (n : Nat) (s : Fin (n + 1)) :
    advance (fun i => (ring n)[i]) (n + 1) s = s := by
  apply Fin.ext
  rw [ring_advance]
  simp [Nat.mod_eq_of_lt s.isLt]

theorem ring_first_return (n k : Nat) (positive : 0 < k) (before : k < n + 1) :
    advance (fun i : Fin (n + 1) => (ring n)[i]) k ⟨0, by omega⟩ ≠ ⟨0, by omega⟩ := by
  intro eq
  have vals := congrArg Fin.val eq
  rw [ring_advance] at vals
  simp only [Nat.zero_add, Nat.mod_eq_of_lt before] at vals
  omega

theorem joined_return (left right : Nat) (s : Fin (left + right + 2)) :
    advance (fun i => (joinRings left right)[i]) (left + right + 2) s = s := by
  rw [join_two_rings]
  exact ring_returns (left + right + 1) s

theorem joined_first_return (left right k : Nat)
    (positive : 0 < k) (before : k < left + right + 2) :
    advance (fun i : Fin (left + right + 2) => (joinRings left right)[i]) k
      ⟨0, by omega⟩ ≠ ⟨0, by omega⟩ := by
  rw [join_two_rings]
  exact ring_first_return (left + right + 1) k positive before

/- Repeating the same contact splits the joined contour back into its two paths. -/
theorem coupling_reversible (a : Action n) (i j : Fin n) :
    (a.swap i.val j.val).swap i.val j.val = a := Vector.swap_swap _ _

theorem encounter_conserves_occupants (p : Participation n V) (i j : Fin n) :
    (memoryStep p (.encounter i j)).occupants.Perm p.occupants :=
  Vector.swap_perm i.isLt j.isLt

end Distinguishability
