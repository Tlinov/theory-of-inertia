import Distinguishability.Exchange

namespace Distinguishability

/- Composition syntax does not prescribe binary physical geometry: its
   associativity is proved below. Leaves can address any natural-size body. -/
inductive Form (n : Nat) where
  | idle
  | contact (i j : Fin n)
  | then (first second : Form n)
  | repeat (child : Form n) (returns : Nat)
  deriving Repr

def Form.execute : Form n → Vector V n → Vector V n
  | .idle, s => s
  | .contact i j, s => s.swap i.val j.val
  | .then first second, s => second.execute (first.execute s)
  | .repeat child k, s => advance child.execute k s

def Form.compile : Form n → Action n
  | .idle => Action.identity n
  | .contact i j => Action.exchange i j
  | .then first second => first.compile.then second.compile
  | .repeat child k => child.compile.power k

theorem hierarchy_correct (form : Form n) (s : Vector V n) :
    form.compile.apply s = form.execute s := by
  induction form generalizing s with
  | idle => simp [Form.compile, Form.execute]
  | contact i j => simp [Form.compile, Form.execute, exchange_matches_swap]
  | «then» first second ihFirst ihSecond =>
    simp [Form.compile, Form.execute, ihFirst, ihSecond]
  | «repeat» child k ih =>
    simp only [Form.compile, Form.execute, action_power_correct]
    have eq : child.compile.apply = child.execute (V := V) := by
      funext s
      exact ih s
    rw [eq]

theorem hierarchical_return_order (a b c : Form n) (s : Vector V n) :
    (Form.then (Form.then a b) c).execute s =
      (Form.then a (Form.then b c)).execute s := rfl

theorem hierarchy_conserves (form : Form n) (s : Vector V n) :
    (form.execute s).Perm s := by
  induction form generalizing s with
  | idle => exact Vector.Perm.refl _
  | contact i j => exact Vector.swap_perm i.isLt j.isLt
  | «then» first second ihFirst ihSecond => exact (ihSecond _).trans (ihFirst _)
  | «repeat» child k ih =>
    change (advance child.execute k s).Perm s
    induction k with
    | zero => exact Vector.Perm.refl _
    | succ k next => exact (ih _).trans next

end Distinguishability
