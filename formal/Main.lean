import Distinguishability
import Lean

open Distinguishability Lean

def expect (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

def values (v : Vector Nat n) : Json := toJson v.toList
def addresses (v : Action n) : Json := toJson (v.toList.map Fin.val)

def relayRoute (n : Nat) : List (Fin n × Fin n) :=
  if h : 0 < n then
    ((List.finRange n).filter fun i => i.val != 0).map fun i => (⟨0, h⟩, i)
  else []

def advanceReport (turns : Nat) (input : List Nat) : IO Json := do
  if input.isEmpty then throw (IO.userError "Provide at least one occupant")
  let state : Vector Nat input.length := ⟨input.toArray, by simp⟩
  let form := compile (relayRoute input.length)
  let begin ← IO.monoNanosNow
  let after := (form.power turns).apply state
  -- Force the result before reading elapsed time.
  let output := after.toList
  let checksum := output.foldl (· + ·) 0
  let finish ← IO.monoNanosNow
  pure <| Json.mkObj [
    ("kind", toJson "compiled-relay"), ("rounds", toJson turns),
    ("input", toJson input), ("output", toJson output),
    ("checksum", toJson checksum), ("table_compositions", toJson (powerCompositions turns)),
    ("power_levels", toJson (powerLevels turns)),
    ("native_elapsed_ns", toJson (finish - begin))]

def quotientReport : IO Json := do
  let small := discoverPartition Examples.duplicate
  let hidden := discoverPartition Examples.hidden
  expect (small.labels == #v[0, 1, 2, 0, 1, 2]) "Expected three future-equivalence classes"
  expect (hidden.labels.toList.eraseDups.length == 4) "Hidden future was erased"
  let some quotient := buildQuotient Examples.duplicate small
    | throw (IO.userError "Quotient commuting certificate rejected")
  let word : List (Fin 2) := [0, 1, 0, 0, 1, 1, 0]
  let before := Examples.duplicate.system
  let compressed := quotient.system
  let start := quotient.representation.encode 3
  let rawTrace := trace before 3 word
  let quotientTrace := trace compressed start word
  expect (rawTrace == quotientTrace) "Quotient changed the observation trace"
  pure <| Json.mkObj [
    ("kind", toJson "certified-future-quotient"),
    ("original_states", toJson (6 : Nat)), ("reachable_classes", toJson (3 : Nat)),
    ("labels", values small.labels), ("representatives", addresses quotient.representatives),
    ("hidden_future_classes", values hidden.labels),
    ("trace", toJson rawTrace), ("quotient_trace", toJson quotientTrace),
    ("all_futures", toJson "certificate_sound + quotient_continuation")]

def memoryReport : IO Json := do
  let p := Examples.blankMemory
  let q := Examples.retainedMemory
  expect (memoryRead p == memoryRead q) "Silent contact changed the current observation"
  let word : List (Contact 3) := [.encounter 1 2, .pass]
  let responseP := memoryRead (run memoryStep p word)
  let responseQ := memoryRead (run memoryStep q word)
  expect (responseP != responseQ) "Retained relation had no causal consequence"
  let first := passMany q 17
  let changed := memoryStep first (.encounter 1 2)
  let accelerated := passMany changed 83
  let detailed := advance (fun p => memoryStep p .pass) 83
    (memoryStep (advance (fun p => memoryStep p .pass) 17 q) (.encounter 1 2))
  expect (accelerated.occupants == detailed.occupants &&
    accelerated.continuation == detailed.continuation) "Interior contact was lost"
  let ignored := passMany q 100
  expect ((memoryStep accelerated .pass).occupants != (memoryStep ignored .pass).occupants)
    "Negative control failed to expose a skipped contact"
  let pair := run affectFirst (p, q) word
  expect (pair.2.occupants == q.occupants && pair.2.continuation == q.continuation)
    "Contact leaked to another participation"
  pure <| Json.mkObj [
    ("kind", toJson "retained-causal-relation"), ("same_current_observation", values (memoryRead p)),
    ("response_without_contact", values responseP), ("response_with_retained_contact", values responseQ),
    ("impact_after_passages", toJson (17 : Nat)),
    ("after_impact", values accelerated.occupants),
    ("skipped_impact_changes_future", toJson true),
    ("other_participation_unchanged", toJson true)]

def couplingReport : IO Json := do
  let before : Participation 8 Nat := ⟨twoRings 2 4, #v[10, 11, 12, 20, 21, 22, 23, 24]⟩
  let after := memoryStep before (.encounter 2 7)
  expect (after.continuation == ring 7) "Two cycles did not join"
  let restored := memoryStep after (.encounter 2 7)
  expect (restored.continuation == before.continuation && restored.occupants == before.occupants)
    "Repeated contact did not restore the two contours"
  let pointer : Fin 8 := 0
  let visits := (List.range 9).map fun k =>
    (advance (fun i : Fin 8 => after.continuation[i]) k pointer).val
  expect (visits == [0, 1, 2, 3, 4, 5, 6, 7, 0]) "Joined contour skipped a participant"
  let uniform : Participation 2 Nat := ⟨ring 1, #v[7, 7]⟩
  expect ((memoryStep uniform .pass).occupants == uniform.occupants)
    "Homogeneous values should return before the address contour"
  pure <| Json.mkObj [
    ("kind", toJson "mutual-link-exchange"),
    ("before_lengths", toJson ([3, 5] : List Nat)), ("structural_first_return", toJson (8 : Nat)),
    ("before_sources", addresses before.continuation),
    ("after_sources", addresses after.continuation),
    ("source_address_visits", toJson visits), ("reversible", toJson true),
    ("homogeneous_value_period", toJson (1 : Nat)), ("homogeneous_address_period", toJson (2 : Nat)),
    ("general_theorem", toJson "join_two_rings + joined_first_return")]

def hierarchyReport : IO Json := do
  let child : Form 7 := .then (.contact 0 1) (.contact 1 2)
  let parent := Form.then (.repeat child 5) (.then (.contact 2 6) (.repeat child 3))
  let input := #v[11, 17, 23, 31, 41, 47, 59]
  let actual := parent.compile.apply input
  expect (actual == parent.execute input) "Nested returns changed execution"
  let newInput := #v[101, 103, 107, 109, 113, 127, 131]
  expect (parent.compile.apply newInput == parent.execute newInput) "Common law failed on a new input"
  pure <| Json.mkObj [
    ("kind", toJson "hierarchical-return"), ("arity", toJson (7 : Nat)),
    ("input", values input), ("output", values actual),
    ("new_input_output", values (parent.compile.apply newInput))]

def demo : IO Unit := do
  let quotient ← quotientReport
  let memory ← memoryReport
  let coupling ← couplingReport
  let hierarchy ← hierarchyReport
  let large ← advanceReport 1000000000 [10, 20, 30, 40, 50, 60, 70]
  let controlState := #v[10, 20, 30, 40, 50, 60, 70]
  let controlRoute := relayRoute 7
  expect (((compile controlRoute).power 137).apply controlState ==
    advance (conduct controlRoute) 137 controlState) "Compiled native execution differs from local exchange"
  IO.println (Json.mkObj [("status", toJson "passed"), ("cases", toJson [quotient, memory, coupling, hierarchy, large])]).pretty

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | [] | ["demo"] => demo
    | "advance" :: turns :: input =>
        let some k := turns.toNat? | throw (IO.userError "Rounds must be a natural number")
        let parsed ← input.mapM fun value =>
          match value.toNat? with
          | some n => pure n
          | none => throw (IO.userError s!"Invalid occupant: {value}")
        IO.println (← advanceReport k parsed).pretty
    | _ => throw (IO.userError "Usage: distinguishability_core [demo | advance ROUNDS VALUE ...]")
    return 0
  catch error =>
    IO.eprintln error.toString
    return 1
