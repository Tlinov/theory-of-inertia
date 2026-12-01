import Distinguishability.Hierarchy

namespace Distinguishability

/- Work counts expanded contacts, including an internally closed return. It is
   an observation of Form, never a replacement for its causal state. -/
def Form.returnWork : Form n → Nat
  | .idle => 0
  | .contact _ _ => 1
  | .then a b => a.returnWork + b.returnWork
  | .repeat child k => k * child.returnWork

def retainedBefore (inner outer : Form n) (holds : Nat) : Form n :=
  .then (.repeat inner holds) outer

theorem retained_before_execute (inner outer : Form n) (holds : Nat)
    (closed : inner.execute s = s) :
    (retainedBefore inner outer holds).execute s = outer.execute s := by
  have fixed : advance inner.execute holds s = s := by
    induction holds with
    | zero => rfl
    | succ k ih => simpa [advance, ih] using closed
  simp [retainedBefore, Form.execute, fixed]

theorem retained_before_work (inner outer : Form n) (holds : Nat) :
    (retainedBefore inner outer holds).returnWork =
      holds * inner.returnWork + outer.returnWork := rfl

theorem more_retention_more_work (inner outer : Form n) (holds extra : Nat) :
    (retainedBefore inner outer holds).returnWork ≤
      (retainedBefore inner outer (holds + extra)).returnWork := by
  simp only [retained_before_work, Nat.add_mul]
  omega

/- Rotating an observation boundary cannot change a whole-period budget.
   The word contains actual retained/released continuations, not spatial sites. -/
def releaseCount (word : List Bool) : Nat := word.countP id
def phaseCut (before after : List Bool) : List Bool := after ++ before

theorem phase_cut_preserves_work (before after : List Bool) :
    (phaseCut before after).length = (before ++ after).length := by
  simp [phaseCut, Nat.add_comm]

theorem phase_cut_preserves_release (before after : List Bool) :
    releaseCount (phaseCut before after) = releaseCount (before ++ after) := by
  simp [phaseCut, releaseCount, Nat.add_comm]

def returnWord (inner outer : Form n) : List Bool → Form n
  | [] => .idle
  | release :: rest => .then (if release then outer else inner) (returnWord inner outer rest)

theorem return_word_work (inner outer : Form n) (word : List Bool) (width : Nat)
    (hi : inner.returnWork = width) (ho : outer.returnWork = width) :
    (returnWord inner outer word).returnWork = word.length * width := by
  induction word with
  | nil => simp [returnWord, Form.returnWork]
  | cons b rest ih =>
    cases b <;> simp [returnWord, Form.returnWork, hi, ho, ih, Nat.succ_mul, Nat.add_comm]

theorem advance_start_commutes (f : S → S) (k : Nat) (s : S) :
    advance f k (f s) = f (advance f k s) := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [advance] using congrArg f ih

theorem return_word_releases (inner outer : Form n) (word : List Bool)
    (closed : ∀ s : Vector V n, inner.execute s = s) (s : Vector V n) :
    (returnWord inner outer word).execute s =
      advance outer.execute (releaseCount word) s := by
  induction word generalizing s with
  | nil => simp [returnWord, Form.execute, releaseCount, advance]
  | cons b rest ih =>
    cases b <;>
      simp [returnWord, Form.execute, releaseCount, closed, ih, advance,
        advance_start_commutes]

theorem return_word_phase_independent (inner outer : Form n) (before after : List Bool)
    (closed : ∀ s : Vector V n, inner.execute s = s) (s : Vector V n) :
    (returnWord inner outer (phaseCut before after)).execute s =
      (returnWord inner outer (before ++ after)).execute s := by
  rw [return_word_releases inner outer _ closed,
      return_word_releases inner outer _ closed, phase_cut_preserves_release]

def returnBlocks (inner outer : Form n) (held free cut : Nat) : Form n :=
  if cut ≤ held then
    .then (.repeat inner (held-cut)) (.then (.repeat outer free) (.repeat inner cut))
  else
    .then (.repeat outer (held+free-cut)) (.then (.repeat inner held) (.repeat outer (cut-held)))

theorem return_blocks_release (inner outer : Form n) (held free cut : Nat)
    (within : cut ≤ held + free)
    (closed : ∀ s : Vector V n, inner.execute s = s) (s : Vector V n) :
    (returnBlocks inner outer held free cut).execute s = advance outer.execute free s := by
  have innerFixed : ∀ k (s : Vector V n), advance inner.execute k s = s := by
    intro k s
    induction k with
    | zero => rfl
    | succ k ih => simpa [advance, ih] using closed s
  unfold returnBlocks
  split
  · simp [Form.execute, innerFixed]
  · rename_i outside
    simp only [Form.execute, innerFixed]
    rw [← advance_add]
    congr 1
    omega

/- The exact rational rate is represented by numerator and denominator.
   Adding held returns increases delay while preserving the released work. -/
structure ReturnRatio where
  released : Nat
  retained : Nat
  positive : 0 < released

def ReturnRatio.denominator (r : ReturnRatio) := r.released + r.retained

theorem return_ratio_positive (r : ReturnRatio) : 0 < r.denominator := by
  have := r.positive
  simp only [ReturnRatio.denominator]
  omega

theorem return_ratio_at_most_one (r : ReturnRatio) : r.released ≤ r.denominator := by
  simp [ReturnRatio.denominator]

theorem return_ratio_cross_monotone (free held extra : Nat) :
    free * (free + held) ≤ free * (free + held + extra) := by
  exact Nat.mul_le_mul_left free (by omega)

/- A shared return burden is computed from the complete retained energy;
   the current phase is carried as a separate argument. -/
def commonBurden (participation otherEnergy _phase : Nat) : Nat :=
  participation * otherEnergy

theorem common_burden_phase_independent (w energy phase otherPhase : Nat) :
    commonBurden w energy phase = commonBurden w energy otherPhase := rfl

theorem common_burden_positive (w energy phase : Nat) (hw : 0 < w) (he : 0 < energy) :
    0 < commonBurden w energy phase := Nat.mul_pos hw he

theorem common_burden_monotone (w energy extra phase : Nat) :
    commonBurden w energy phase ≤ commonBurden w (energy + extra) phase := by
  exact Nat.mul_le_mul_left w (by omega)

/- Cleared-denominator renewal balance. Positive released work gives the
   delay total/released and the reciprocal clock rate released/total. -/
theorem mutual_renewal_balance (free held work : Int) :
    (free + held) * work = free + held + held * work ↔
      free * work = free + held := by
  rw [Int.add_mul]
  omega

/- More than two periods: the local return budget reads only explicitly
   participating neighbors. This theorem asserts dependency, not a speed in
   externally assigned units. -/
def participating (neighbors : A → List (A × Nat)) (i j : A) : Prop :=
  ∃ weight, (j, weight) ∈ neighbors i

def periodBurden (neighbors : A → List (A × Nat)) (energy : A → Nat) : A → Nat :=
  fun i => ((neighbors i).map fun (j, weight) => weight * energy j).sum

theorem period_burden_local (neighbors : A → List (A × Nat)) :
    DependsOn (periodBurden neighbors) (participating neighbors) := by
  intro x y i same
  unfold periodBurden
  congr 1
  apply List.map_congr_left
  intro pair member
  obtain ⟨j, weight⟩ := pair
  exact congrArg (fun value => weight * value) (same j ⟨weight, member⟩)

theorem period_burden_causal (neighbors : A → List (A × Nat)) (changed : A → Prop)
    (x y : A → Nat) (same : ∀ i, ¬ changed i → x i = y i) :
    ∀ k i, ¬ Cone (participating neighbors) changed k i →
      advance (periodBurden neighbors) k x i = advance (periodBurden neighbors) k y i := by
  exact causal_cone (periodBurden neighbors) (participating neighbors)
    (period_burden_local neighbors) changed x y same

def transferLedger : List Int → List Int
  | [] => []
  | force :: rest => (-force) :: force :: transferLedger rest

theorem transfer_ledger_balanced (forces : List Int) : (transferLedger forces).sum = 0 := by
  induction forces with
  | nil => rfl
  | cons force rest ih =>
    simp only [transferLedger, List.sum_cons, ih]
    omega

theorem joined_transfer_ledgers_balanced (first second : List Int) :
    (transferLedger first ++ transferLedger second).sum = 0 := by
  simp [transfer_ledger_balanced]

end Distinguishability
