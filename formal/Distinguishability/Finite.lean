import Distinguishability.Dynamics

namespace Distinguishability

/- Finite certificates are checked exhaustively over states and admissible
   contacts, then the generic theorem covers input words of arbitrary length. -/
structure FiniteSystem (states inputs : Nat) where
  next : Vector (Vector (Fin states) inputs) states
  observations : Vector Nat states
  deriving Repr

def FiniteSystem.system (m : FiniteSystem n a) : System (Fin n) (Fin a) Nat where
  step := fun s i => m.next[s][i]
  observe := fun s => m.observations[s]

def Stable (m : FiniteSystem n a) (labels : Vector Nat n) : Prop :=
  ∀ s t : Fin n, labels[s] = labels[t] →
    m.observations[s] = m.observations[t] ∧
    ∀ i : Fin a, labels[m.next[s][i]] = labels[m.next[t][i]]

instance (m : FiniteSystem n a) (labels : Vector Nat n) : Decidable (Stable m labels) :=
  inferInstanceAs (Decidable (∀ s t : Fin n, labels[s] = labels[t] →
    m.observations[s] = m.observations[t] ∧
    ∀ i : Fin a, labels[m.next[s][i]] = labels[m.next[t][i]]))

structure CertifiedPartition (m : FiniteSystem n a) where
  labels : Vector Nat n
  stable : Stable m labels

theorem certificate_sound {n a : Nat} {m : FiniteSystem n a}
    (c : CertifiedPartition m) {s t : Fin n}
    (h : c.labels[s] = c.labels[t]) : FutureEq m.system s t := by
  apply bisimulation_sound m.system (fun s t => c.labels[s] = c.labels[t])
  · intro s t eq
    exact (c.stable s t eq).1
  · intro s t i eq
    exact (c.stable s t eq).2 i
  · exact h

def identityLabels (n : Nat) : Vector Nat n := Vector.ofFn fun i => i.val

theorem identity_stable (m : FiniteSystem n a) : Stable m (identityLabels n) := by
  intro s t h
  have eq : s = t := Fin.ext (by simpa [identityLabels] using h)
  subst t
  exact ⟨rfl, fun _ => rfl⟩

def refine (m : FiniteSystem n a) (labels : Vector Nat n) : Vector Nat n :=
  let signatures := Vector.ofFn fun s : Fin n =>
    (labels[s], m.observations[s], Vector.ofFn fun i : Fin a => labels[m.next[s][i]])
  Vector.ofFn fun s => signatures.toList.idxOf signatures[s]

/- Fuel bounds preparation cost, not the physical law. Every returned partition
   is certified, including the identity fallback if preparation is interrupted. -/
def discover (m : FiniteSystem n a) (fuel : Nat) (labels : Vector Nat n) :
    CertifiedPartition m :=
  if h : Stable m labels then ⟨labels, h⟩ else
    match fuel with
    | 0 => ⟨identityLabels n, identity_stable m⟩
    | k + 1 => discover m k (refine m labels)

def discoverPartition (m : FiniteSystem n a) : CertifiedPartition m :=
  discover m n m.observations

theorem discovered_merge_sound (m : FiniteSystem n a) (s t : Fin n)
    (h : (discoverPartition m).labels[s] = (discoverPartition m).labels[t]) :
    FutureEq m.system s t := certificate_sound (discoverPartition m) h

/- The quotient executes on representatives, each with a proof that it is
   canonical. The constructor checks its complete commuting square. -/
def Canonical (m : FiniteSystem n a) (reps : Vector (Fin n) n) : Prop :=
  ∀ s : Fin n, reps[reps[s]] = reps[s] ∧
    m.observations[reps[s]] = m.observations[s] ∧
    ∀ i : Fin a, reps[m.next[reps[s]][i]] = reps[m.next[s][i]]

instance (m : FiniteSystem n a) (reps : Vector (Fin n) n) : Decidable (Canonical m reps) :=
  inferInstanceAs (Decidable (∀ s : Fin n, reps[reps[s]] = reps[s] ∧
    m.observations[reps[s]] = m.observations[s] ∧
    ∀ i : Fin a, reps[m.next[reps[s]][i]] = reps[m.next[s][i]]))

structure CertifiedQuotient (m : FiniteSystem n a) where
  representatives : Vector (Fin n) n
  canonical : Canonical m representatives

def CertifiedQuotient.State {n a : Nat} {m : FiniteSystem n a} (q : CertifiedQuotient m) :=
  {s : Fin n // q.representatives[s] = s}

def CertifiedQuotient.system {m : FiniteSystem n a} (q : CertifiedQuotient m) :
    System q.State (Fin a) Nat where
  step := fun s i =>
    ⟨q.representatives[m.next[s.val][i]], (q.canonical (m.next[s.val][i])).1⟩
  observe := fun s => m.observations[s.val]

def CertifiedQuotient.representation {m : FiniteSystem n a} (q : CertifiedQuotient m) :
    Representation m.system q.system where
  encode := fun s => ⟨q.representatives[s], (q.canonical s).1⟩
  next := by
    intro s i
    apply Subtype.ext
    exact ((q.canonical s).2.2 i).symm
  observation := fun s => (q.canonical s).2.1

def buildQuotient (m : FiniteSystem n a) (c : CertifiedPartition m) :
    Option (CertifiedQuotient m) :=
  let reps := Vector.ofFn fun s : Fin n =>
    ((List.finRange n).find? fun t => c.labels[t] == c.labels[s]).getD s
  if h : Canonical m reps then some ⟨reps, h⟩ else none

theorem quotient_continuation {m : FiniteSystem n a} (q : CertifiedQuotient m)
    (s : Fin n) (word : List (Fin a)) :
    q.system.observe (run q.system.step (q.representation.encode s) word) =
      m.system.observe (run m.system.step s word) :=
  representation_observation q.representation s word

/- A structural certificate holds once for every future word. Neither a score,
   a count of past matches, nor a bound on future word length justifies a merge. -/

end Distinguishability
