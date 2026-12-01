import Distinguishability.EchoContactHistory

namespace Distinguishability

local instance (p : Q8 → Prop) [DecidablePred p] : Decidable (∀ u : Q8, p u) :=
  decidable_of_iff (∀ s a b : Bool, p (s,a,b))
    ⟨fun h ⟨s,a,b⟩ => h s a b, fun h s a b => h (s,a,b)⟩

/-- Transverse proposals are the successive left translates of the incoming
    arm. The first return and the signed transport along it are checked below. -/
def helicalCircuit (a b : Q8) : List Q8 :=
  [b, q8Mul a b, q8Mul a (q8Mul a b), q8Mul a (q8Mul a (q8Mul a b))]

def helicalTravel (a b s : Q8) : Q8 := (helicalCircuit a b).foldl q8Mul s

theorem transverse_first_return_and_sheet : ∀ a b : Q8, q8AntiCommutes a b = true →
    let hands := helicalCircuit a b
    hands.Nodup ∧ q8Mul a (q8Mul a (q8Mul a (q8Mul a b))) = b ∧
    hands = [b,q8Mul a b,q8Inv b,q8Inv (q8Mul a b)] ∧
    ∀ s : Q8, helicalTravel a b s = q8Mul s q8MinusZero ∧
      helicalTravel a b (helicalTravel a b s) = s := by decide +kernel

theorem transverse_phase_origin : ∀ a b s g : Q8, q8AntiCommutes a b = true →
    helicalTravel a (q8Mul a b) (q8Mul g s) = q8Mul g (helicalTravel a b s) := by
  decide +kernel

theorem transverse_repeated_circuits (a b s : Q8) (perp : q8AntiCommutes a b = true)
    (n : Nat) : advance (helicalTravel a b) (2*n) s = s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, advance_add, ih]
    exact ((transverse_first_return_and_sheet a b perp).2.2.2 s).2

def helicalPortOrder (a b : Q8) : List Q8 :=
  [a,q8Inv a,b,q8Inv b,q8Mul a b,q8Inv (q8Mul a b)]

/-- A shortest preparation path to the common address uv = vu is written by
    the first of u and v offered at the source. Its carried sign keeps order. -/
def twoContactReference (order : List Q8) (u v : Q8) : Q8 :=
  if order.idxOf u ≤ order.idxOf v then q8Mul u v else q8Mul v u

def helicalOpenPorts (order : List Q8) (u frame : Q8) : Nat :=
  (order.filter fun v => v != q8Inv u &&
    q8Mul (q8Mul frame q8MinusZero) v == twoContactReference order u v).length

theorem helical_first_shell_port_counts : ∀ a b : Q8, q8AntiCommutes a b = true →
    let order := helicalPortOrder a b
    order.map (fun u => helicalOpenPorts order u u) = [0,0,2,2,4,4] ∧
    order.map (fun u => helicalOpenPorts order u (q8Mul u q8MinusZero)) = [5,5,3,3,1,1] := by
  decide +kernel

/-- The immediate inward step from the prepared sheet cancels the launch.
    Requiring a turn before this inward step interchanges the eligible sheet. -/
theorem helical_inward_window : ∀ a b : Q8, q8AntiCommutes a b = true →
    q8Mul a (q8Inv a) = q8PlusZero ∧ q8Mul (helicalTravel a b a) (q8Inv a) = q8MinusZero := by
  decide +kernel

/-- k outward offers transmit from the prepared sheet, and 5-k from its
    partner. A failed outward offer starts a new offer on the opposite sheet.
    Gating the inward port as well adds one retry on the prepared sheet. -/
def oneShellEscape (k retry : Rat) : Rat := (6*k+retry*(5-k))/(36-k*retry)

theorem helical_first_shell_balance (k retry x y : Rat) (lo : 0 ≤ k) (ki : k ≤ 5)
    (rr : retry ≤ 6) (forward : 6*x = k+retry*y) (reverse : 6*y = 5-k+k*x) :
    x = oneShellEscape k retry := by
  have cmp := Rat.mul_le_mul_of_nonneg_right rr lo
  have cut := Rat.div_mul_cancel (a := 6*k+retry*(5-k))
    (Rat.ne_of_gt (show 0 < 36-k*retry by grind))
  have bal : (36-k*retry)*x = 6*k+retry*(5-k) := by grind
  unfold oneShellEscape
  have eq : (36-k*retry)*(x-(6*k+retry*(5-k))/(36-k*retry))=0 := by grind
  rcases Rat.mul_eq_zero.mp eq with h | h <;> grind

def preparedShellEscape (a b : Q8) (bothFaces : Bool) : Rat :=
  let order := helicalPortOrder a b
  ((order.map fun u => helicalOpenPorts order u u).map fun (k : Nat) =>
    oneShellEscape k ((if bothFaces then 6 else 5)-(k:Rat))).sum / order.length

theorem helical_one_shell_exact : ∀ a b : Q8, q8AntiCommutes a b = true →
    preparedShellEscape a b false = 3133/4320 ∧ preparedShellEscape a b true = 55/63 := by
  intro a b h
  have c := (helical_first_shell_port_counts a b h).1
  dsimp only [preparedShellEscape]
  rw [c]
  change _ / (6:Rat) = _ ∧ _ / (6:Rat) = _
  decide +kernel

end Distinguishability
