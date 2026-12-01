import Distinguishability.Exchange

namespace Distinguishability

/- A retained relation is itself executable. A contact can change that relation;
   future passages use the changed form. This is a minimal plastic-memory model,
   not a model of language, statistical learning or biological neurons. -/
structure Participation (n : Nat) (V : Type) where
  continuation : Action n
  occupants : Vector V n
  deriving Repr

inductive Contact (n : Nat) where
  | pass
  | encounter (i j : Fin n)

def memoryStep (p : Participation n V) : Contact n → Participation n V
  | .pass => { p with occupants := p.continuation.apply p.occupants }
  | .encounter i j =>
      { continuation := p.continuation.swap i.val j.val
        occupants := p.occupants.swap i.val j.val }

def memoryRead (p : Participation n V) : Vector V n := p.occupants

def ClosedRouting (p : Participation n V) : Prop :=
  p.continuation.Perm (Action.identity n)

theorem encounter_keeps_routing (p : Participation n V) (c : Contact n)
    (closed : ClosedRouting p) : ClosedRouting (memoryStep p c) := by
  cases c with
  | pass => exact closed
  | encounter i j => exact (Vector.swap_perm i.isLt j.isLt).trans closed

theorem memory_step_conserves (p : Participation n V) (c : Contact n)
    (closed : ClosedRouting p) : (memoryStep p c).occupants.Perm p.occupants := by
  cases c with
  | pass => exact action_permutation_conserves p.continuation closed p.occupants
  | encounter i j => exact Vector.swap_perm i.isLt j.isLt

theorem memory_run_conserves (p : Participation n V) (word : List (Contact n))
    (closed : ClosedRouting p) : (run memoryStep p word).occupants.Perm p.occupants := by
  induction word generalizing p with
  | nil => exact Vector.Perm.refl _
  | cons c rest ih =>
    exact (ih (memoryStep p c) (encounter_keeps_routing p c closed)).trans
      (memory_step_conserves p c closed)

def memorySystem (n : Nat) (V : Type) : System (Participation n V) (Contact n) (Vector V n) where
  step := memoryStep
  observe := memoryRead

def passMany (p : Participation n V) (k : Nat) : Participation n V :=
  { p with occupants := (p.continuation.power k).apply p.occupants }

theorem pass_keeps_form (p : Participation n V) :
    (memoryStep p .pass).continuation = p.continuation := rfl

theorem pass_many_correct (p : Participation n V) (k : Nat) :
    passMany p k = advance (fun p => memoryStep p .pass) k p := by
  have form : ∀ k, (advance (fun p => memoryStep p .pass) k p).continuation = p.continuation := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact ih
  have occ : ∀ k, (advance (fun p => memoryStep p .pass) k p).occupants =
      advance p.continuation.apply k p.occupants := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change (advance (fun p => memoryStep p .pass) k p).continuation.apply
        (advance (fun p => memoryStep p .pass) k p).occupants = _
      rw [form k, ih]
      rfl
  cases p with
  | mk cont occupants =>
    simp only [passMany, action_power_correct]
    have hf := form k
    have ho := occ k
    cases h : advance (fun p => memoryStep p .pass) k (Participation.mk cont occupants) with
    | mk c o =>
      have hc : c = cont := by simpa only [h] using hf
      have hv : o = advance cont.apply k occupants := by simpa only [h] using ho
      subst c
      subst o
      rfl

def affectFirst (p : Participation n V × Participation n V) (i : Contact n) :=
  (memoryStep p.1 i, p.2)

theorem separate_participation (p q : Participation n V) (word : List (Contact n)) :
    (run affectFirst (p, q) word).2 = q := by
  induction word generalizing p with
  | nil => rfl
  | cons i rest ih => exact ih (memoryStep p i)

end Distinguishability
