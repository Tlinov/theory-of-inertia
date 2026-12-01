import Distinguishability
import Lean

open Distinguishability Lean

def main (args : List String) : IO Unit := do
  let [leftText, rightText] := args
    | throw (IO.userError "Usage: return_geometry LEFT_MINUS_ONE RIGHT_MINUS_ONE")
  let some left := leftText.toNat? | throw (IO.userError "Invalid left period")
  let some right := rightText.toNat? | throw (IO.userError "Invalid right period")
  if left + right > 10000 then throw (IO.userError "Observation size exceeds 10002")
  let joined := joinRings left right
  let origin : Fin (left + right + 2) := ⟨0, by omega⟩
  let visit := fun k => advance (fun i => joined[i]) k origin
  let literal := (List.range (left + right + 2)).map fun k => (visit k).val
  let closes := visit (left + right + 2) == origin
  unless closes && literal.eraseDups.length == left + right + 2 do
    throw (IO.userError "Joined return failed")
  IO.println <| (Json.mkObj [
    ("left_period",toJson (left+1)),("right_period",toJson (right+1)),
    ("successors",toJson (joined.toList.map Fin.val)),
    ("literal_return_path",toJson literal),("closes",toJson closes)]).compress
