import Std

/-!
Relational continuation. Inputs are actual admissible interactions. A word length
indexes an observation request; no elapsed-time counter is read by the law.
All statements below quantify over arbitrary types, states and finite input words.
-/
namespace Distinguishability

structure System (State Input Observation : Type) where
  step : State → Input → State
  observe : State → Observation

def run (step : S → I → S) : S → List I → S
  | s, [] => s
  | s, i :: rest => run step (step s i) rest

theorem run_append (step : S → I → S) (s : S) (a b : List I) :
    run step s (a ++ b) = run step (run step s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons i a ih => exact ih (step s i)

def FutureEq (m : System S I O) (s t : S) : Prop :=
  ∀ word, m.observe (run m.step s word) = m.observe (run m.step t word)

theorem future_refl (m : System S I O) (s : S) : FutureEq m s s := by
  intro word
  rfl

theorem future_symm (m : System S I O) (h : FutureEq m s t) : FutureEq m t s := by
  intro word
  exact (h word).symm

theorem future_trans (m : System S I O)
    (h : FutureEq m s t) (k : FutureEq m t u) : FutureEq m s u := by
  intro word
  exact (h word).trans (k word)

theorem future_observe (m : System S I O) (h : FutureEq m s t) :
    m.observe s = m.observe t := h []

theorem future_step (m : System S I O) (h : FutureEq m s t) (i : I) :
    FutureEq m (m.step s i) (m.step t i) := by
  intro word
  exact h (i :: word)

def trace (m : System S I O) : S → List I → List O
  | s, [] => [m.observe s]
  | s, i :: rest => m.observe s :: trace m (m.step s i) rest

theorem future_trace (m : System S I O) (h : FutureEq m s t) (word : List I) :
    trace m s word = trace m t word := by
  induction word generalizing s t with
  | nil => simp only [trace, future_observe m h]
  | cons i rest ih =>
    simp only [trace, future_observe m h, ih (future_step m h i)]

/- A finite certificate can check these two local obligations. Their consequence
   is equality for every future word, without choosing a finite test horizon. -/
theorem bisimulation_sound (m : System S I O) (R : S → S → Prop)
    (obs : ∀ s t, R s t → m.observe s = m.observe t)
    (next : ∀ s t i, R s t → R (m.step s i) (m.step t i))
    (h : R s t) : FutureEq m s t := by
  intro word
  induction word generalizing s t with
  | nil => exact obs s t h
  | cons i rest ih => exact ih (next s t i h)

theorem future_is_greatest_bisimulation (m : System S I O) (R : S → S → Prop)
    (obs : ∀ s t, R s t → m.observe s = m.observe t)
    (next : ∀ s t i, R s t → R (m.step s i) (m.step t i)) :
    ∀ s t, R s t → FutureEq m s t := by
  intro s t h
  exact bisimulation_sound m R obs next h

structure Representation (m : System S I O) (q : System Q I O) where
  encode : S → Q
  next : ∀ s i, encode (m.step s i) = q.step (encode s) i
  observation : ∀ s, q.observe (encode s) = m.observe s

section RepresentationLaws
variable {S I O Q : Type} {m : System S I O} {q : System Q I O}

theorem representation_run (r : Representation m q) (s : S) (word : List I) :
    r.encode (run m.step s word) = run q.step (r.encode s) word := by
  induction word generalizing s with
  | nil => rfl
  | cons i rest ih => simpa [run, r.next] using ih (m.step s i)

theorem representation_observation (r : Representation m q) (s : S) (word : List I) :
    q.observe (run q.step (r.encode s) word) = m.observe (run m.step s word) := by
  rw [← representation_run r]
  exact r.observation _

theorem safe_merge (r : Representation m q) (h : r.encode s = r.encode t) :
    FutureEq m s t := by
  intro word
  rw [← representation_observation r s word, ← representation_observation r t word, h]

end RepresentationLaws

/- Diagnostics may be arbitrary, including reset or replacement at every input. -/
def instrument (step : S → I → S) (log : S → D → I → D) : S × D → I → S × D :=
  fun sd i => (step sd.1 i, log sd.1 sd.2 i)

theorem diagnostics_erasure (step : S → I → S) (log : S → D → I → D)
    (s : S) (d : D) (word : List I) :
    (run (instrument step log) (s, d) word).1 = run step s word := by
  induction word generalizing s d with
  | nil => rfl
  | cons i rest ih => exact ih (step s i) (log s d i)

def advance (f : S → S) : Nat → S → S
  | 0, s => s
  | n + 1, s => f (advance f n s)

theorem advance_add (f : S → S) (m n : Nat) (s : S) :
    advance f (m + n) s = advance f n (advance f m s) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

theorem fold_blocks (f : S → S) (width repeats : Nat) (s : S) :
    advance (advance f width) repeats s = advance f (repeats * width) s := by
  induction repeats with
  | zero => simp [advance]
  | succ k ih => simp only [advance, Nat.succ_mul, advance_add, ih]

theorem periodic_return (f : S → S) (s : S) (width : Nat)
    (closed : advance f width s = s) (repeats : Nat) :
    advance f (repeats * width) s = s := by
  induction repeats with
  | zero => simp [advance]
  | succ k ih => simp only [Nat.succ_mul, advance_add, ih, closed]

theorem periodic_remainder (f : S → S) (s : S) (width repeats rest : Nat)
    (closed : advance f width s = s) :
    advance f (repeats * width + rest) s = advance f rest s := by
  rw [advance_add, periodic_return f s width closed repeats]

/- The full state need not recur. A compiled block acts on each new input state. -/
theorem folded_intervention (f : S → S) (impact : S → S)
    (width before after : Nat) (s : S) :
    advance (advance f width) after (impact (advance (advance f width) before s)) =
      advance f (after * width) (impact (advance f (before * width) s)) := by
  rw [fold_blocks, fold_blocks]

theorem changed_law_intervention (beforeLaw afterLaw : S → S) (impact : S → S)
    (beforeWidth afterWidth before after : Nat) (s : S) :
    advance (advance afterLaw afterWidth) after
        (impact (advance (advance beforeLaw beforeWidth) before s)) =
      advance afterLaw (after * afterWidth)
        (impact (advance beforeLaw (before * beforeWidth) s)) := by
  rw [fold_blocks, fold_blocks]

/- Conditional locality: depends is an explicit hypothesis about the law. -/
def DependsOn (f : (A → V) → (A → V)) (deps : A → A → Prop) : Prop :=
  ∀ x y i, (∀ j, deps i j → x j = y j) → f x i = f y i

def Cone (deps : A → A → Prop) (changed : A → Prop) : Nat → A → Prop
  | 0, i => changed i
  | n + 1, i => ∃ j, deps i j ∧ Cone deps changed n j

theorem causal_cone (f : (A → V) → (A → V)) (deps : A → A → Prop)
    (locality : DependsOn f deps) (changed : A → Prop)
    (x y : A → V) (same : ∀ i, ¬ changed i → x i = y i) :
    ∀ n i, ¬ Cone deps changed n i → advance f n x i = advance f n y i := by
  intro n
  induction n with
  | zero => exact same
  | succ n ih =>
    intro i outside
    apply locality
    intro j dep
    apply ih j
    intro inside
    exact outside ⟨j, dep, inside⟩

/- A local return is a reusable boundary condition, not a stopped process. -/
theorem relative_return_continues (m : System S I O) (s : S) (cycle rest : List I)
    (closed : FutureEq m (run m.step s cycle) s) :
    m.observe (run m.step s (cycle ++ rest)) = m.observe (run m.step s rest) := by
  rw [run_append]
  exact closed rest

end Distinguishability
