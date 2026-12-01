import Distinguishability.Memory
import Distinguishability.Hierarchy

namespace Distinguishability

/- A changed address carries both its resident and its continuation. The
   conjugacy concerns all future internal passages, not one matching bit. -/
def movedContinuation (move : A → A) (next : A → A) : A → A :=
  fun site => move (next (move site))

theorem moved_continuation_future (move next : A → A)
    (back : ∀ a, move (move a) = a) (site : A) (turns : Nat) :
    advance (movedContinuation move next) turns (move site) =
      move (advance next turns site) := by
  induction turns with
  | zero => rfl
  | succ n ih =>
    simp only [advance, ih, movedContinuation, back]

theorem moved_continuation_return (move next : A → A)
    (back : ∀ a, move (move a) = a) (site : A) (turns : Nat) :
    advance (movedContinuation move next) turns (move site) = move site ↔
      advance next turns site = site := by
  rw [moved_continuation_future move next back]
  constructor
  · intro same
    have := congrArg move same
    simpa only [back] using this
  · exact congrArg move

def movedResidents (move : A → A) (residents : A → V) : A → V :=
  fun site => residents (move site)

theorem moved_resident_keeps_identity (move : A → A)
    (back : ∀ a, move (move a) = a) (residents : A → V) (site : A) :
    movedResidents move residents (move site) = residents site := by
  simp [movedResidents, back]

/- Literal small witness used by the executor: capture a singleton, pass the
   merged cycle, close the old seam, then undo the body's phase displacement. -/
def twoSiteBody (a p outside : V) : Participation 3 V :=
  ⟨#v[1, 0, 2], #v[a, p, outside]⟩

def twoSiteSeam (state : Participation 3 V) : Participation 3 V :=
  memoryStep
    (memoryStep (memoryStep (memoryStep state (.encounter 0 2)) .pass)
      (.encounter 1 0)) .pass

theorem two_site_seam_preserves_tagged_body (a p outside : V) :
    twoSiteSeam (twoSiteBody a p outside) =
      Participation.mk #v[0, 2, 1] #v[outside, p, a] := by
  rfl

/- All eight instructions are contacts. Their directed readings on A,B are
   11,11,10,10,00,00,01,01. Auxiliary identities return as well as body bits. -/
def intrinsicReturnWord : List (Fin 5 × Fin 5) :=
  [(0,3), (0,3), (0,1), (1,2), (0,4), (0,4), (1,2), (0,1)]

theorem intrinsic_return_closed (residents : Vector V 5) :
    conduct intrinsicReturnWord residents = residents := by
  have closed : compile intrinsicReturnWord = Action.identity 5 := by decide
  rw [← compile_correct, closed, action_identity]

theorem intrinsic_return_preserves_participants (residents : Vector V 5) :
    (conduct intrinsicReturnWord residents).Perm residents :=
  conduct_conserves intrinsicReturnWord residents

theorem intrinsic_return_folded (residents : Vector V 5) (turns : Nat) :
    ((compile intrinsicReturnWord).power turns).apply residents = residents := by
  rw [compiled_power_correct]
  induction turns with
  | zero => rfl
  | succ n ih => simp only [advance, ih, intrinsic_return_closed]

def localExchange [DecidableEq A] (left right : A) (state : A → V) : A → V :=
  fun site => if site = left then state right else if site = right then state left else state site

theorem independent_exchanges_commute [DecidableEq A]
    (a b c d : A) (state : A → V)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    localExchange a b (localExchange c d state) =
      localExchange c d (localExchange a b state) := by
  have ca := Ne.symm ac
  have da := Ne.symm ad
  have cb := Ne.symm bc
  have db := Ne.symm bd
  funext site
  by_cases ha : site = a <;> by_cases hb : site = b <;>
    by_cases hc : site = c <;> by_cases hd : site = d <;>
    simp_all [localExchange]

/- Readings occur between sending and receiving a causal reply. These bounds
   use only the reference period's own order, with no common real time. -/
theorem causal_reference_interval (send₀ read₀ reply₀ send₁ read₁ reply₁ : Int)
    (first_before : send₀ ≤ read₀) (first_after : read₀ ≤ reply₀)
    (last_before : send₁ ≤ read₁) (last_after : read₁ ≤ reply₁) :
    send₁ - reply₀ ≤ read₁ - read₀ ∧ read₁ - read₀ ≤ reply₁ - send₀ := by
  omega

/- A boundary opens two existing participants into opposed continuations. -/
def directedContact (give receive : Fin 4) : Fin 4 → Int :=
  fun channel => (if channel = receive then 1 else 0) - (if channel = give then 1 else 0)

theorem opposed_continuations_balance (give receive channel : Fin 4) :
    directedContact give receive channel + directedContact receive give channel = 0 := by
  simp only [directedContact]
  omega

/- The residual belongs to the body's finite child word. An external step is
   released only when all its children have returned. No position is rounded. -/
theorem retained_transport_residue (children contributions : Nat) (positive : 0 < children) :
    (contributions / children) * children + contributions % children = contributions ∧
      contributions % children < children := by
  constructor
  · simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div contributions children
  · exact Nat.mod_lt contributions positive

theorem retained_transport_next_return (children contributions : Nat) (positive : 0 < children) :
    (contributions + children) / children = contributions / children + 1 ∧
      (contributions + children) % children = contributions % children := by
  constructor
  · exact Nat.add_div_right contributions positive
  · exact Nat.add_mod_right contributions children

/- Binding distinct participants to one shared word preserves every partial
   execution, including external encounters between complete returns. -/
theorem exchange_binding_commutes (bind : V → W) (word : List (Fin n × Fin n))
    (residents : Vector V n) :
    (conduct word residents).map bind = conduct word (residents.map bind) := by
  induction word generalizing residents with
  | nil => rfl
  | cons pair rest ih =>
    simp only [conduct]
    rw [ih]
    congr 1
    apply Vector.ext
    intro i
    intro hi
    by_cases first : i = pair.1.val <;> by_cases second : i = pair.2.val <;>
      simp [Vector.getElem_map, first, second]

/- A whole received word is an exact fold of incoming/resident handovers.
   The outgoing word followed by the final resident is the original word. -/
def relayResidents (resident : V) : List V → V × List V
  | [] => (resident, [])
  | arrived :: rest =>
    let result := relayResidents arrived rest
    (result.1, resident :: result.2)

theorem relay_word_inventory (arrivals : List V) (resident : V) :
    (relayResidents resident arrivals).2 ++ [(relayResidents resident arrivals).1] =
      resident :: arrivals := by
  induction arrivals generalizing resident with
  | nil => rfl
  | cons arrived rest ih =>
    simpa only [relayResidents, List.cons_append] using congrArg (List.cons resident) (ih arrived)

def participationMeasure (weight : V → Nat) (participants : List V) : Nat :=
  (participants.map weight).sum

theorem relay_positive_measure (weight : V → Nat) (arrivals : List V) (resident : V) :
    participationMeasure weight
      ((relayResidents resident arrivals).2 ++ [(relayResidents resident arrivals).1]) =
        participationMeasure weight (resident :: arrivals) := by
  rw [relay_word_inventory]

/- Ownership changes, including a split pair or one member waiting for its
   partner, move actual list members. The measure is additive and positive. -/
theorem opened_pair_positive_measure (weight : V → Nat) (a b : V)
    (source retained outgoing : List V) :
    participationMeasure weight (a :: b :: source) +
      participationMeasure weight retained + participationMeasure weight outgoing =
    participationMeasure weight source + participationMeasure weight (a :: retained) +
      participationMeasure weight (b :: outgoing) := by
  simp only [participationMeasure, List.map_cons, List.sum_cons]
  omega

theorem returned_member_positive_measure (weight : V → Nat) (a : V)
    (outgoing waiting : List V) :
    participationMeasure weight (a :: outgoing) + participationMeasure weight waiting =
      participationMeasure weight outgoing + participationMeasure weight (a :: waiting) := by
  simp only [participationMeasure, List.map_cons, List.sum_cons]
  omega

theorem participation_measure_nonnegative (weight : V → Nat) (participants : List V) :
    0 ≤ participationMeasure weight participants := Nat.zero_le _

/- The observable quadratic change of a directed residual depends on its
   previous state. A fixed cost per incoming pair does not establish this law. -/
theorem directed_square_increment (momentum : Int) :
    (momentum + 1) * (momentum + 1) - momentum * momentum = 2 * momentum + 1 := by
  simp only [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]
  omega

def pathEnd (first : V) : List V → V
  | [] => first
  | next :: rest => pathEnd next rest

def netCutCrossing (inside : V → Int) (first : V) : List V → Int
  | [] => 0
  | next :: rest => inside first - inside next + netCutCrossing inside next rest

theorem causal_path_cut_telescopes (inside : V → Int) (first : V) (rest : List V) :
    netCutCrossing inside first rest = inside first - inside (pathEnd first rest) := by
  induction rest generalizing first with
  | nil => simp [netCutCrossing, pathEnd]
  | cons next rest ih =>
    simp only [netCutCrossing, pathEnd, ih]
    omega

theorem returned_source_crosses_cut_once (inside : V → Int) (first : V) (rest : List V)
    (starts_inside : inside first = 1) (ends_outside : inside (pathEnd first rest) = 0) :
    netCutCrossing inside first rest = 1 := by
  rw [causal_path_cut_telescopes, starts_inside, ends_outside]
  omega

end Distinguishability
