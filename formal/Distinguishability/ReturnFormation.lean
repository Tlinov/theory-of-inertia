import Distinguishability.ActiveReturns

namespace Distinguishability

structure FormationWitness (S I O P : Type) where
  boundary : S
  word : List I
  members : List O
  outward : P
  deriving DecidableEq

def returnConfirmed [DecidableEq S] [DecidableEq I] [DecidableEq O] [DecidableEq P]
    (previous : Option (FormationWitness S I O P)) (current : FormationWitness S I O P)
    (entry : S) (unreturned : List O) (complete : Bool) : Bool :=
  decide (unreturned = [] ∧ entry = current.boundary ∧ complete = true ∧ previous = some current)

theorem confirmation_requires_owned_closure
    [DecidableEq S] [DecidableEq I] [DecidableEq O] [DecidableEq P]
    (previous : Option (FormationWitness S I O P)) (current : FormationWitness S I O P)
    (entry : S) (unreturned : List O) (complete : Bool)
    (confirmed : returnConfirmed previous current entry unreturned complete = true) :
    unreturned = [] ∧ entry = current.boundary ∧ complete = true ∧ previous = some current := by
  simpa [returnConfirmed] using confirmed

theorem first_owned_return_is_not_confirmation
    [DecidableEq S] [DecidableEq I] [DecidableEq O] [DecidableEq P]
    (current : FormationWitness S I O P) (entry : S) (unreturned : List O) (complete : Bool) :
    returnConfirmed none current entry unreturned complete = false := by simp [returnConfirmed]

theorem unfinished_ownership_blocks_formation
    [DecidableEq S] [DecidableEq I] [DecidableEq O] [DecidableEq P]
    (previous : Option (FormationWitness S I O P)) (current : FormationWitness S I O P)
    (entry : S) (owner : O) (rest : List O) (complete : Bool) :
    returnConfirmed previous current entry (owner :: rest) complete = false := by simp [returnConfirmed]

theorem incomplete_participation_blocks_formation
    [DecidableEq S] [DecidableEq I] [DecidableEq O] [DecidableEq P]
    (previous : Option (FormationWitness S I O P)) (current : FormationWitness S I O P)
    (entry : S) (unreturned : List O) :
    returnConfirmed previous current entry unreturned false = false := by simp [returnConfirmed]

theorem changed_internal_phase_blocks_confirmation
    [DecidableEq S] [DecidableEq I] [DecidableEq O] [DecidableEq P]
    (previous : Option (FormationWitness S I O P)) (current : FormationWitness S I O P)
    (entry : S) (unreturned : List O) (complete : Bool) (changed : entry ≠ current.boundary) :
    returnConfirmed previous current entry unreturned complete = false := by simp [returnConfirmed, changed]

theorem different_return_word_blocks_confirmation
    [DecidableEq S] [DecidableEq I] [DecidableEq O] [DecidableEq P]
    (previous current : FormationWitness S I O P) (entry : S) (unreturned : List O) (complete : Bool)
    (changed : previous.word ≠ current.word) :
    returnConfirmed (some previous) current entry unreturned complete = false := by
  have different : previous ≠ current := fun h => changed (congrArg FormationWitness.word h)
  simp [returnConfirmed, different]

theorem different_owners_block_confirmation
    [DecidableEq S] [DecidableEq I] [DecidableEq O] [DecidableEq P]
    (previous current : FormationWitness S I O P) (entry : S) (unreturned : List O) (complete : Bool)
    (changed : previous.members ≠ current.members) :
    returnConfirmed (some previous) current entry unreturned complete = false := by
  have different : previous ≠ current := fun h => changed (congrArg FormationWitness.members h)
  simp [returnConfirmed, different]

theorem changed_outward_continuation_blocks_confirmation
    [DecidableEq S] [DecidableEq I] [DecidableEq O] [DecidableEq P]
    (previous current : FormationWitness S I O P) (entry : S) (unreturned : List O) (complete : Bool)
    (changed : previous.outward ≠ current.outward) :
    returnConfirmed (some previous) current entry unreturned complete = false := by
  have different : previous ≠ current := fun h => changed (congrArg FormationWitness.outward h)
  simp [returnConfirmed, different]

theorem equal_consecutive_closed_returns_confirm
    [DecidableEq S] [DecidableEq I] [DecidableEq O] [DecidableEq P]
    (current : FormationWitness S I O P) :
    returnConfirmed (some current) current current.boundary [] true = true := by simp [returnConfirmed]

/- Moving existing owned blocks into a new owner preserves all constituents
   and leaves the exterior blocks in their order. -/
theorem formation_preserves_inventory (first second : List V) (outside : List (List V)) :
    ((first ++ second) :: outside).flatten = (first :: second :: outside).flatten := by
  simp [List.flatten, List.append_assoc]

theorem formation_preserves_unique_constituents (first second : List V) (outside : List (List V))
    (unique : (first :: second :: outside).flatten.Nodup) :
    ((first ++ second) :: outside).flatten.Nodup := by
  rw [formation_preserves_inventory]
  exact unique

theorem confirmed_return_preserves_outward_future (step : S → I → S) (s : S)
    (word future : List I) (closed : run step s word = s) :
    run step s (word ++ future) = run step s future := by rw [run_append, closed]

theorem two_executed_returns_restore_boundary (step : S → I → S) (s : S)
    (word : List I) (closed : run step s word = s) :
    run step s (word ++ word) = s := by rw [run_append, closed, closed]

def mutualReturnWord (arrive reply : I) (residentReturn callerReturn : List I) : List I :=
  arrive :: residentReturn ++ reply :: callerReturn

theorem mutual_return_contact_count (arrive reply : I) (residentReturn callerReturn : List I) :
    (mutualReturnWord arrive reply residentReturn callerReturn).length =
      residentReturn.length + callerReturn.length + 2 := by
  simp [mutualReturnWord, List.length_append]
  omega

end Distinguishability
