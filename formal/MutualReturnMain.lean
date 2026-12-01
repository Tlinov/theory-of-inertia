import Distinguishability
import Lean

open Distinguishability Lean

def executeReturn (args : List String) : IO Json := do
  let [heldText, freeText, phaseText] := args
    | throw (IO.userError "Usage: mutual_return HELD RELEASED PHASE")
  let some held := heldText.toNat? | throw (IO.userError "Invalid held returns")
  let some free := freeText.toNat? | throw (IO.userError "Invalid released returns")
  let some phase := phaseText.toNat? | throw (IO.userError "Invalid phase")
  if free == 0 then throw (IO.userError "Require a released return")
  let inner : Form 6 := .then (.contact 0 1) (.contact 0 1)
  let outer : Form 6 := .then (.contact 2 3) (.contact 4 5)
  let total := held + free
  let cut := phase % total
  let form := returnBlocks inner outer held free cut
  let initial : Vector Nat 6 := #v[11, 13, 17, 19, 23, 29]
  let actual := form.compile.apply initial
  let expected := (outer.compile.power free).apply initial
  unless actual == expected && form.returnWork == 2*total do
    throw (IO.userError "Retained/released execution mismatch")
  if total ≤ 2000 then
    let word := List.replicate held false ++ List.replicate free true
    let shifted := phaseCut (word.take cut) (word.drop cut)
    unless (returnWord inner outer shifted).execute initial == actual &&
        releaseCount shifted == free do throw (IO.userError "Literal return execution mismatch")
  return Json.mkObj [
    ("held",toJson held),("released",toJson free),("phase",toJson phase),
    ("expanded_contacts",toJson form.returnWork),
    ("rate_numerator",toJson free),("rate_denominator",toJson total),
    ("literal_executed",toJson (decide (total ≤ 2000))),
    ("final_state",toJson actual.toList),("passed",toJson true)]

def executeReturnBatch : List String → IO (List Json)
  | [] => pure []
  | a :: b :: c :: rest => do
    let result ← executeReturn [a,b,c]
    let results ← executeReturnBatch rest
    return result :: results
  | _ => throw (IO.userError "Usage: mutual_return HELD RELEASED PHASE [HELD RELEASED PHASE ...]")

def main (args : List String) : IO Unit := do
  if args.isEmpty then throw (IO.userError "At least one return budget is required")
  let results ← executeReturnBatch args
  IO.println (Json.arr results.toArray).compress
