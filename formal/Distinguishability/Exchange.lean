import Distinguishability.Dynamics

namespace Distinguishability

/- A table is a concrete, materialized continuation. Any Nat size is allowed.
   It is a pullback: output position i reads source position table[i]. -/
abbrev Action (n : Nat) := Vector (Fin n) n

def Action.identity (n : Nat) : Action n := Vector.ofFn id

def Action.apply (a : Action n) (state : Vector V n) : Vector V n :=
  Vector.ofFn fun i => state[a[i]]

def Action.then (a b : Action n) : Action n := Vector.ofFn fun i => a[b[i]]

@[simp] theorem action_identity (s : Vector V n) :
    (Action.identity n).apply s = s := by
  apply Vector.ext
  intro i hi
  simp [Action.apply, Action.identity]

@[simp] theorem action_composition (a b : Action n) (s : Vector V n) :
    (a.then b).apply s = b.apply (a.apply s) := by
  apply Vector.ext
  intro i hi
  simp [Action.apply, Action.then]

def Action.exchange (i j : Fin n) : Action n :=
  Vector.ofFn fun k => if k = i then j else if k = j then i else k

theorem exchange_matches_swap (i j : Fin n) (s : Vector V n) :
    (Action.exchange i j).apply s = s.swap i.val j.val := by
  apply Vector.ext
  intro k hk
  by_cases ki : k = i.val
  · simp [Action.apply, Action.exchange, Fin.ext_iff, ki]
  · by_cases kj : k = j.val
    · have ji : j.val ≠ i.val := by omega
      simp [Action.apply, Action.exchange, Fin.ext_iff, kj, ji]
    · simp [Action.apply, Action.exchange, Fin.ext_iff, ki, kj]

theorem exchange_conserves (i j : Fin n) (s : Vector V n) :
    ((Action.exchange i j).apply s).Perm s := by
  rw [exchange_matches_swap]
  exact Vector.swap_perm i.isLt j.isLt

def Action.power (a : Action n) (k : Nat) : Action n :=
  if h : k = 0 then Action.identity n
  else
    let half := a.power (k / 2)
    let square := half.then half
    if k % 2 = 0 then square else square.then a
termination_by k
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

theorem action_power_correct (a : Action n) (k : Nat) (s : Vector V n) :
    (a.power k).apply s = advance a.apply k s := by
  induction k using Nat.strongRecOn generalizing s with
  | ind k ih =>
    rw [Action.power]
    split
    · rename_i zero
      subst k
      simp [advance]
    · rename_i nonzero
      have half_lt : k / 2 < k := Nat.div_lt_self (Nat.pos_of_ne_zero nonzero) (by decide)
      have half := ih (k / 2) half_lt
      split
      · rename_i even
        simp only [action_composition, half]
        rw [← advance_add]
        congr 1
        omega
      · rename_i odd
        simp only [action_composition, half]
        change a.apply (advance a.apply (k / 2) (advance a.apply (k / 2) s)) = _
        rw [← advance_add]
        change advance a.apply (k / 2 + k / 2 + 1) s = _
        congr 1
        omega

/- Compiling a route performs all local contacts once. -/
def compile : List (Fin n × Fin n) → Action n
  | [] => Action.identity n
  | (i, j) :: rest => (Action.exchange i j).then (compile rest)

def conduct : List (Fin n × Fin n) → Vector V n → Vector V n
  | [], s => s
  | (i, j) :: rest, s => conduct rest (s.swap i.val j.val)

theorem compile_correct (route : List (Fin n × Fin n)) (s : Vector V n) :
    (compile route).apply s = conduct route s := by
  induction route generalizing s with
  | nil => simp [compile, conduct]
  | cons p rest ih => simp [compile, conduct, exchange_matches_swap, ih]

theorem conduct_conserves (route : List (Fin n × Fin n)) (s : Vector V n) :
    (conduct route s).Perm s := by
  induction route generalizing s with
  | nil => exact Vector.Perm.refl _
  | cons p rest ih =>
    exact (ih (s.swap p.1.val p.2.val)).trans (Vector.swap_perm p.1.isLt p.2.isLt)

theorem compiled_power_correct (route : List (Fin n × Fin n)) (k : Nat) (s : Vector V n) :
    ((compile route).power k).apply s = advance (conduct route) k s := by
  rw [action_power_correct]
  have law : (compile route).apply = conduct (V := V) route := by
    funext state
    exact compile_correct route state
  rw [law]

/- This is the actual dependency relation of the table executor. -/
def Action.applyFunction (a : Action n) (s : Fin n → V) : Fin n → V :=
  fun i => s a[i]

theorem action_depends_on (a : Action n) :
    DependsOn (V := V) a.applyFunction (fun i j => j = a[i]) := by
  intro x y i same
  exact same a[i] rfl

theorem vector_function_agree (a : Action n) (s : Vector V n) (i : Fin n) :
    (a.apply s)[i] = a.applyFunction (fun j => s[j]) i := by
  simp [Action.apply, Action.applyFunction]

theorem action_as_map (a : Action n) (s : Vector V n) :
    a.apply s = a.map (fun i => s[i]) := by
  apply Vector.ext
  intro i hi
  simp [Action.apply]

theorem action_permutation_conserves (a : Action n)
    (closed : a.Perm (Action.identity n)) (s : Vector V n) :
    (a.apply s).Perm s := by
  have mapped := closed.toList.map (fun i => s[i])
  have identityMap : (Action.identity n).map (fun i => s[i]) = s := by
    rw [← action_as_map]
    exact action_identity s
  apply Vector.Perm.of_toList_perm
  rw [action_as_map]
  simpa only [← Vector.toList_map, identityMap] using mapped

theorem compiled_power_conserves (route : List (Fin n × Fin n)) (k : Nat) (s : Vector V n) :
    (((compile route).power k).apply s).Perm s := by
  rw [compiled_power_correct]
  induction k with
  | zero => exact Vector.Perm.refl _
  | succ k ih => exact (conduct_conserves route _).trans ih

/- Count table compositions, not seconds or hardware instructions. -/
def powerLevels (k : Nat) : Nat :=
  if h : k = 0 then 0 else 1 + powerLevels (k / 2)
termination_by k
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

def powerCompositions (k : Nat) : Nat :=
  if h : k = 0 then 0 else powerCompositions (k / 2) + 1 + (if k % 2 = 0 then 0 else 1)
termination_by k
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

theorem power_composition_bound (k : Nat) : powerCompositions k ≤ 2 * powerLevels k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [powerCompositions, powerLevels]
    split
    · simp_all
    · rename_i h
      have small := ih (k / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide))
      split <;> omega

end Distinguishability
