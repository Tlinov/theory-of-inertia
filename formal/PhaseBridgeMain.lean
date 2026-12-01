import Distinguishability
import Lean

open Distinguishability Lean

def adjacentPath (start goal : Fin n) : List (Fin n) :=
  if h : start.val ≤ goal.val then
    (List.finRange (goal.val - start.val)).map fun k =>
      ⟨start.val + k.val + 1, by have := k.isLt; have := goal.isLt; omega⟩
  else
    (List.finRange (start.val - goal.val)).map fun k =>
      ⟨start.val - k.val - 1, by have := start.isLt; omega⟩

def main (args : List String) : IO Unit := do
  let [sizeText, startText, goalText] := args
    | throw (IO.userError "Usage: phase_bridge SIZE START GOAL")
  let some size := sizeText.toNat? | throw (IO.userError "Invalid size")
  let some start := startText.toNat? | throw (IO.userError "Invalid start")
  let some goal := goalText.toNat? | throw (IO.userError "Invalid goal")
  if size > 1000 then throw (IO.userError "Use the proved compressed representation for large carriers")
  if hs : start < size then
    if hg : goal < size then
      let i : Fin size := ⟨start, hs⟩
      let j : Fin size := ⟨goal, hg⟩
      let path := adjacentPath i j
      let route := markerRoute i path
      let before := phaseMarker i
      let literal := conduct route before
      let folded := (compile route).apply before
      unless literal == phaseMarker j && folded == literal do
        throw (IO.userError "Binary/macro commuting check failed")
      let adjacent := route.all fun (a,b) => a.val+1==b.val || b.val+1==a.val
      unless adjacent do throw (IO.userError "Nonlocal micro-contact")
      IO.println <| (Json.mkObj [
        ("size",toJson size),("start",toJson start),("goal",toJson goal),
        ("adjacent_exchanges",toJson route.length),("all_contacts_adjacent",toJson adjacent),
        ("initial_bits",toJson before.toList),("final_bits",toJson literal.toList),
        ("compiled_equals_literal",toJson (folded==literal))]).compress
    else throw (IO.userError "Goal outside carrier")
  else throw (IO.userError "Start outside carrier")
