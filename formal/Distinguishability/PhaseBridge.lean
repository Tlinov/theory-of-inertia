import Distinguishability.Exchange

namespace Distinguishability

/- A phase register has one A marker among B slots. The marker address is its
   retained phase, not a diagnostic count. Exchange is the existing executor. -/
def phaseMarker (i : Fin n) : Vector Bool n :=
  Vector.ofFn fun j => decide (j = i)

theorem marker_exchange (i j : Fin n) :
    (Action.exchange i j).apply (phaseMarker i) = phaseMarker j := by
  apply Vector.ext
  intro k hk
  by_cases ij : i = j
  · subst j
    simp [Action.apply, Action.exchange, phaseMarker]
  · by_cases ki : (⟨k, hk⟩ : Fin n) = i
    · simp [Action.apply, Action.exchange, phaseMarker, ki, ij, Ne.symm ij]
    · by_cases kj : (⟨k, hk⟩ : Fin n) = j
      · simp [Action.apply, Action.exchange, phaseMarker, kj]
      · simp [Action.apply, Action.exchange, phaseMarker, ki, kj]

theorem phase_marker_injective (i j : Fin n)
    (same : phaseMarker i = phaseMarker j) : i = j := by
  have atI := congrArg (fun v : Vector Bool n => v[i]) same
  simpa [phaseMarker] using atI.symm

def markerRoute (current : Fin n) : List (Fin n) → List (Fin n × Fin n)
  | [] => []
  | next :: rest => (current, next) :: markerRoute next rest

def markerDestination (current : Fin n) : List (Fin n) → Fin n
  | [] => current
  | next :: rest => markerDestination next rest

theorem marker_walk (current : Fin n) (path : List (Fin n)) :
    (compile (markerRoute current path)).apply (phaseMarker current) =
      phaseMarker (markerDestination current path) := by
  induction path generalizing current with
  | nil => simp [markerRoute, markerDestination, compile]
  | cons next rest ih =>
    simp only [markerRoute, compile, action_composition, marker_exchange,
      markerDestination]
    exact ih next

def encodePhases (q : Fin nodes → Fin slots) : Fin nodes → Vector Bool slots :=
  fun i => phaseMarker (q i)

def transferPhases (q next : Fin nodes → Fin slots)
    (bits : Fin nodes → Vector Bool slots) : Fin nodes → Vector Bool slots :=
  fun i => (Action.exchange (q i) (next i)).apply (bits i)

theorem phase_transfer_commutes (q next : Fin nodes → Fin slots) :
    transferPhases q next (encodePhases q) = encodePhases next := by
  funext i
  exact marker_exchange (q i) (next i)

/- Two retained phase slices are sufficient. Any fixed deterministic local kick
   gives a reversible integer recurrence; rounding is inside that same kick. -/
abbrev PhaseField (nodes : Nat) := Fin nodes → Int
abbrev PhaseMemory (nodes : Nat) := PhaseField nodes × PhaseField nodes

def phaseForward (kick : PhaseField nodes → PhaseField nodes)
    (state : PhaseMemory nodes) : PhaseMemory nodes :=
  (state.2, fun i => 2 * state.2 i - state.1 i + kick state.2 i)

def phaseBackward (kick : PhaseField nodes → PhaseField nodes)
    (state : PhaseMemory nodes) : PhaseMemory nodes :=
  (fun i => 2 * state.1 i - state.2 i + kick state.1 i, state.1)

theorem phase_backward_forward (kick : PhaseField nodes → PhaseField nodes)
    (state : PhaseMemory nodes) : phaseBackward kick (phaseForward kick state) = state := by
  apply Prod.ext
  · funext i
    simp only [phaseForward, phaseBackward]
    omega
  · rfl

theorem phase_forward_backward (kick : PhaseField nodes → PhaseField nodes)
    (state : PhaseMemory nodes) : phaseForward kick (phaseBackward kick state) = state := by
  apply Prod.ext
  · rfl
  · funext i
    simp only [phaseForward, phaseBackward]
    omega

def phaseFits (slots : Nat) (origin : Int) (q : PhaseField nodes) : Prop :=
  ∀ i, 0 ≤ origin + q i ∧ origin + q i < (slots : Int)

def phaseIndices (origin : Int) (q : PhaseField nodes)
    (fits : phaseFits slots origin q) : Fin nodes → Fin slots :=
  fun i => ⟨(origin + q i).toNat, by have := fits i; omega⟩

theorem phase_indices_decode (origin : Int) (q : PhaseField nodes)
    (fits : phaseFits slots origin q) (i : Fin nodes) :
    ((phaseIndices origin q fits i).val : Int) - origin = q i := by
  have := fits i
  simp only [phaseIndices]
  omega

def encodePhaseMemory (origin : Int) (state : PhaseMemory nodes)
    (fits : phaseFits slots origin state.1 ∧ phaseFits slots origin state.2) :=
  (encodePhases (phaseIndices origin state.1 fits.1),
   encodePhases (phaseIndices origin state.2 fits.2))

theorem phase_memory_encoding_injective (origin : Int) (s t : PhaseMemory nodes)
    (sf : phaseFits slots origin s.1 ∧ phaseFits slots origin s.2)
    (tf : phaseFits slots origin t.1 ∧ phaseFits slots origin t.2)
    (same : encodePhaseMemory origin s sf = encodePhaseMemory origin t tf) : s = t := by
  apply Prod.ext
  · funext i
    have h := congrArg (fun p => p.1 i) same
    have indices := phase_marker_injective _ _ h
    have decoded := congrArg (fun a : Fin slots => (a.val : Int) - origin) indices
    simpa only [phase_indices_decode] using decoded
  · funext i
    have h := congrArg (fun p => p.2 i) same
    have indices := phase_marker_injective _ _ h
    have decoded := congrArg (fun a : Fin slots => (a.val : Int) - origin) indices
    simpa only [phase_indices_decode] using decoded

def binaryPhaseForward (kick : PhaseField nodes → PhaseField nodes)
    (origin : Int) (state : PhaseMemory nodes)
    (fits : phaseFits slots origin state.1 ∧ phaseFits slots origin state.2)
    (nextFits : phaseFits slots origin (phaseForward kick state).1 ∧
                phaseFits slots origin (phaseForward kick state).2)
    (bits : (Fin nodes → Vector Bool slots) × (Fin nodes → Vector Bool slots)) :=
  (transferPhases (phaseIndices origin state.1 fits.1)
      (phaseIndices origin (phaseForward kick state).1 nextFits.1) bits.1,
   transferPhases (phaseIndices origin state.2 fits.2)
      (phaseIndices origin (phaseForward kick state).2 nextFits.2) bits.2)

theorem phase_forward_refines_binary (kick : PhaseField nodes → PhaseField nodes)
    (origin : Int) (state : PhaseMemory nodes)
    (fits : phaseFits slots origin state.1 ∧ phaseFits slots origin state.2)
    (nextFits : phaseFits slots origin (phaseForward kick state).1 ∧
                phaseFits slots origin (phaseForward kick state).2) :
    binaryPhaseForward kick origin state fits nextFits (encodePhaseMemory origin state fits) =
      encodePhaseMemory origin (phaseForward kick state) nextFits := by
  apply Prod.ext
  · exact phase_transfer_commutes _ _
  · exact phase_transfer_commutes _ _

theorem action_preserves_uniform (action : Action n) (value : V) :
    action.apply (Vector.replicate n value) = Vector.replicate n value := by
  apply Vector.ext
  intro i hi
  simp [Action.apply]

end Distinguishability
