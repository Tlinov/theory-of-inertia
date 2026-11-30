import PeriodicInertia.RelationalSpaceAndSignedZero

namespace PeriodicInertia

/-!
# Relay Period Trees, Ownership DAG Reclamation, Rational Counter-Continuations, and Partial-Return Factoring

This 31st module of `PeriodicInertia` proves four groups of exact mathematical theorems about
nested period trees, directed ownership graphs, integer/rational counter-continuation algebra,
and modular arithmetic (`0` external packages, `0%` floating-point arithmetic, pure kernel
verification; physical interpretation on `pm` dynamics is kept strictly separate from these
mathematical theorems):

1. **Relay period trees, Farey/Stern-Brocot mediants, structural isomers, `2 * d` subform-reference
   compression, and `d`-step depth-descent phase evaluation (`fastTowerStand`):**
   - `TurnChain`, `RelayForm`, and the stack walker `RelayWalk` / `relayStep` advance without
     storing numeric lengths or using `+` inside the step rule;
   - `relay_return_period_eq_leaf_sum`: for **every** relay tree and primary environment,
     `relayStep` returns to `homeWalk` at the exact sum of elementary leaf lengths (`T(<A, B>) = T_A + T_B`,
     never earlier), in contrast to parallel `lcm` synchronization (`p₁ * p₂ * p₃` for coprime periods
     in `crt_composite_period_ring_isomorphism`);
   - `causal_mediant_and_stern_brocot_coprime`: combining forms with leaf counts `(b₁, a₁)` and
     `(b₂, a₂)` yields `(b₁ + b₂, a₁ + a₂)`, and under Farey adjacency (`a₁ * b₂ - b₁ * a₂ = 1`)
     gives coprime mediant `Nat.Coprime (b₁ + b₂) (a₁ + a₂)` (`∀ a₁, b₁, a₂, b₂ : Nat`);
   - `structural_isomers_5_and_8_distinct_handoff_traces`: all `5` forms over `(T_A = 1, T_B = 2)`
     have period `5` and all `4` forms over `(T_A = 2, T_B = 3)` have period `8`, with pairwise
     distinct top-level `handoffTrace`s;
   - `doubling_tower_exponential_compression` and `fast_tower_stand_eq_advance`: the doubling
     tower `P_{d+1} = <P_d, P_d>` has return period `T_d = 2^d`, stores `L_d = 2 * d` subform
     references in the form table (subform links, not bits), and evaluates `fastTowerStand d k`
     in exact `d` outer recursive frame-descent steps matching `advance relayStep k initTowerStand`
     for all `d, k : Nat` (distinct from bigint division bit-cost or unfolded tree construction).

2. **Ownership DAG acyclicity under birth/reclamation and confluent three-mode cascade reclamation:**
   - `ownership_dag_preserved_under_birth`: separating immutable `ownershipEdges` of closed forms
     from arbitrary (possibly cyclic) `interactionEdges`, birth referencing only existing live
     forms preserves strict birth order `w < u` across arbitrary births, reclamations, and cyclic
     interactions, ruling out ownership cycles;
   - `three_memory_modes_partition` and `release_cascade_exact_survival_and_confluence`: on any
     finite acyclic ownership graph with retention roots `R` (given live roots and an initially
     share-closed live set), live nodes partition into `IsActive`, `IsLatent`, and `IsReclaimable`,
     and local `keepers = 0` cascade reclamation terminates, reclaims **all and only** `IsReclaimable`,
     leaves `0` dangling references on `Active ∪ Latent`, and is independent of zero-keeper node
     selection order.

3. **Proved read/write locality of independent events and recursive `⟨P, Q, S⟩` history algebra:**
   - `causal_diamond_commutes`, `pairwise_disjoint_batch_perm_invariant`, and `twoNodeRelayEvent` /
     `two_node_relay_events_commute`: transitions over `State = Loc → Val` with proved `write_frame`
     and `read_local` commute when footprints are disjoint (and under arbitrary batch permutations),
     instantiated on a concrete two-node periodic handoff step;
   - `paused_step_displacement_bound_and_extremes` and `completed_internal_turns_antitone`:
     for steps with `Δx ∈ {-1, 0, +1}` on external transitions and `Δx = 0` on internal ones,
     `|x(T) - x(0)| ≤ T` (with exact equality criterion), and `(T - m₂) / k ≤ (T - m₁) / k` for
     `m₁ ≤ m₂`, `k ≥ 1` (plus an explicit non-strict step at `k ≥ 2`);
   - `counter_continuation_identity_and_scaling` and `pythagorean_rational_velocity_and_addition`:
     for general rational `(p, q)` it is the **quadratic** invariant `I = 4 * p * q = T^2 - X^2`
     that stays rational without square roots; `scaleCounter a b` preserves `I` and forms an exact
     group, while on quadratically parameterized states `p = a^2, q = b^2` (`X = a^2 - b^2`) linear
     `τ_step = 2 * a * b` is rational with `v^2 + τ^2 = 1` (`a = 3, b = 1 → p = 9, q = 1, v = 4/5,
     τ = 3/5`) and exact rational velocity composition;
   - `lagrange_history_deficit_eq_pairwise_squares`: recursive `CounterHistory` trees and arbitrary
     segment lists carry additive `O(1)` summary `Summary = ⟨P, Q, S⟩` (`T = P + Q, X = P - Q,
     τ_path = 2 S, D = 4(P Q - S^2)`), subhistory concatenation formula, generalized Lagrange
     identity `D(xs) = 4 * pairwiseCrossSqSum xs ≥ 0` (`τ_path^2 ≤ T^2 - X^2`), exact proportionality
     criterion `D(xs) = 0 ↔ ∀ i < j, a_i * b_j = a_j * b_i`, and explicit contrasts (`[(1,1)]` vs
     `[(1,0),(0,1)]`, round-trip `[(3,1),(1,3)]`, and opposite intermediate shifts `+8` vs `-8` for
     `[(3,1),(1,3)]` vs `[(1,3),(3,1)]` under identical `Summary = ⟨10, 10, 6⟩`).

4. **Mixed-sheet CRT involutions (with exact parity) and partial-return period factoring:**
   - `mixed_sheet_involution_exposes_both_factors`: for coprime `p, q > 2` (`N = p * q`), constructs
     the **unique** `x < N` with `x ≡ 1 [MOD p]` and `x ≡ q - 1 [MOD q]`, proving `x * x ≡ 1 [MOD N]`,
     `x ≠ 1`, `x ≠ N - 1`, `Nat.gcd (x - 1) N = p * Nat.gcd 2 q`, `Nat.gcd (x + 1) N = q * Nat.gcd 2 p`,
     strict non-triviality `1 < Nat.gcd (x - 1) N < N` for all coprime `p, q > 2` (with explicit even
     check `p = 3, q = 4, N = 12, x = 7 → gcd(6, 12) = 6`), and exact `= p`, `= q` for odd `p, q`;
   - `partial_return_exposes_factor`: for all `x, y : Nat` and coprime `p, q > 1` (`N = p * q`),
     `x % p = y % p` and `x % q ≠ y % q` imply `1 < d ∧ d < N ∧ p ∣ d ∧ d ∣ N` for
     `d = Nat.gcd (Int.natAbs ((x : Int) - (y : Int))) N`.
-/

-- ============================================================================
-- 1. Relay Period Trees, Mediant Composition, Structural Isomers & Compression
-- ============================================================================

/-- Non-empty chain of elementary causal turns inside a primary period (no numeric counter). -/
inductive TurnChain where
  | lastTurn : TurnChain
  | nextTurn : TurnChain → TurnChain
  deriving DecidableEq, Repr

/-- Inductive AST of relay forms over primary labels `Prim`:
    either a primary turn-leaf `.prim p` or a composite `.relay first second rest`
    with at least two sequential shares and **no stored numeric period**. -/
inductive RelayForm (Prim : Type) where
  | prim  : Prim → RelayForm Prim
  | relay : RelayForm Prim → RelayForm Prim → List (RelayForm Prim) → RelayForm Prim

/-- Number-free stack walker over a `RelayForm`:
    `cur` is the remaining turn chain of the active primary leaf, and `stack` holds
    pending sibling share lists from inner to outer `.relay` frames. -/
structure RelayWalk (Prim : Type) where
  cur   : TurnChain
  stack : List (List (RelayForm Prim))

/-- Enter the initial station of `form` above ancestor frames `frames` (no `+` used). -/
def enterForm {Prim : Type} (env : Prim → TurnChain) :
    RelayForm Prim → List (List (RelayForm Prim)) → RelayWalk Prim
  | .prim p, frames => { cur := env p, stack := frames }
  | .relay f1 f2 rest, frames => enterForm env f1 ((f2 :: rest) :: frames)

/-- Canonical home station of `root`. -/
def homeWalk {Prim : Type} (env : Prim → TurnChain) (root : RelayForm Prim) : RelayWalk Prim :=
  enterForm env root []

/-- Climb finished frames and hand the baton to the next waiting share, or wrap to `root` home. -/
def climbAndHandoff {Prim : Type} (env : Prim → TurnChain) (root : RelayForm Prim) :
    List (List (RelayForm Prim)) → RelayWalk Prim
  | [] => homeWalk env root
  | [] :: parentFrames => climbAndHandoff env root parentFrames
  | (nextShare :: remShares) :: parentFrames =>
    enterForm env nextShare (remShares :: parentFrames)

/-- Single elementary step of `RelayWalk` (contains **no `+` or numeric counter**). -/
def relayStep {Prim : Type} (env : Prim → TurnChain) (root : RelayForm Prim)
    (w : RelayWalk Prim) : RelayWalk Prim :=
  match w.cur with
  | .nextTurn rem => { cur := rem, stack := w.stack }
  | .lastTurn => climbAndHandoff env root w.stack

/-- Mathematical measurement of elementary turns in a `TurnChain` (external to `relayStep`). -/
def turnCount : TurnChain → Nat
  | .lastTurn => 1
  | .nextTurn rem => turnCount rem + 1

theorem turnCount_pos : ∀ (tc : TurnChain), 1 ≤ turnCount tc
  | .lastTurn => Nat.le_refl 1
  | .nextTurn rem => by have := turnCount_pos rem; dsimp [turnCount]; omega

mutual
  /-- Sum of elementary leaf turns across a `RelayForm`. -/
  def leafTurnSum {Prim : Type} (env : Prim → TurnChain) : RelayForm Prim → Nat
    | .prim p => turnCount (env p)
    | .relay f1 f2 rest =>
      leafTurnSum env f1 + (leafTurnSum env f2 + listLeafTurnSum env rest)

  def listLeafTurnSum {Prim : Type} (env : Prim → TurnChain) : List (RelayForm Prim) → Nat
    | [] => 0
    | f :: fs => leafTurnSum env f + listLeafTurnSum env fs
end

theorem leafTurnSum_pos {Prim : Type} (env : Prim → TurnChain) :
    ∀ (f : RelayForm Prim), 1 ≤ leafTurnSum env f
  | .prim p => turnCount_pos (env p)
  | .relay f1 _ _ => by
    have h1 := leafTurnSum_pos env f1
    simp only [leafTurnSum]; omega

def stackTurnSum {Prim : Type} (env : Prim → TurnChain) : List (List (RelayForm Prim)) → Nat
  | [] => 0
  | fr :: frs => listLeafTurnSum env fr + stackTurnSum env frs

/-- Remaining elementary ticks before `RelayWalk` wraps back to `homeWalk`. -/
def remTicks {Prim : Type} (env : Prim → TurnChain) (w : RelayWalk Prim) : Nat :=
  turnCount w.cur + stackTurnSum env w.stack

theorem remTicks_enterForm {Prim : Type} (env : Prim → TurnChain) :
    ∀ (f : RelayForm Prim) (frames : List (List (RelayForm Prim))),
      remTicks env (enterForm env f frames) = leafTurnSum env f + stackTurnSum env frames
  | .prim p, frames => rfl
  | .relay f1 f2 rest, frames => by
    dsimp [enterForm]
    rw [remTicks_enterForm env f1 ((f2 :: rest) :: frames)]
    simp only [leafTurnSum, stackTurnSum, listLeafTurnSum]
    omega

theorem remTicks_homeWalk {Prim : Type} (env : Prim → TurnChain) (root : RelayForm Prim) :
    remTicks env (homeWalk env root) = leafTurnSum env root := by
  dsimp [homeWalk]
  rw [remTicks_enterForm]
  simp [stackTurnSum]

theorem climbAndHandoff_when_zero {Prim : Type} (env : Prim → TurnChain) (root : RelayForm Prim) :
    ∀ (frames : List (List (RelayForm Prim))),
      stackTurnSum env frames = 0 →
      climbAndHandoff env root frames = homeWalk env root
  | [], _ => rfl
  | [] :: frs, h => by
    dsimp [stackTurnSum, listLeafTurnSum] at h
    dsimp [climbAndHandoff]
    exact climbAndHandoff_when_zero env root frs (by omega)
  | (g :: gs) :: frs, h => by
    exfalso
    have hg := leafTurnSum_pos env g
    simp only [stackTurnSum, listLeafTurnSum] at h
    omega

theorem climbAndHandoff_when_pos {Prim : Type} (env : Prim → TurnChain) (root : RelayForm Prim) :
    ∀ (frames : List (List (RelayForm Prim))),
      1 ≤ stackTurnSum env frames →
      remTicks env (climbAndHandoff env root frames) = stackTurnSum env frames
  | [], h => by simp [stackTurnSum] at h
  | [] :: frs, h => by
    dsimp [stackTurnSum, listLeafTurnSum] at h
    dsimp [climbAndHandoff, stackTurnSum, listLeafTurnSum]
    rw [Nat.zero_add] at h ⊢
    exact climbAndHandoff_when_pos env root frs h
  | (g :: gs) :: frs, _ => by
    dsimp [climbAndHandoff]
    rw [remTicks_enterForm]
    simp only [stackTurnSum, listLeafTurnSum]
    omega

theorem relayStep_decrements_or_wraps {Prim : Type} (env : Prim → TurnChain)
    (root : RelayForm Prim) (w : RelayWalk Prim) :
    (remTicks env w = 1 → relayStep env root w = homeWalk env root) ∧
    (2 ≤ remTicks env w → remTicks env (relayStep env root w) = remTicks env w - 1) := by
  cases hcur : w.cur with
  | lastTurn =>
    have hrem : remTicks env w = 1 + stackTurnSum env w.stack := by
      dsimp [remTicks]; rw [hcur]; rfl
    constructor
    · intro h1
      have hs0 : stackTurnSum env w.stack = 0 := by omega
      dsimp [relayStep]; rw [hcur]
      exact climbAndHandoff_when_zero env root w.stack hs0
    · intro h2
      have hsPos : 1 ≤ stackTurnSum env w.stack := by omega
      dsimp [relayStep]; rw [hcur]
      rw [climbAndHandoff_when_pos env root w.stack hsPos]
      omega
  | nextTurn rem =>
    have htc := turnCount_pos rem
    have hrem : remTicks env w = turnCount rem + 1 + stackTurnSum env w.stack := by
      dsimp [remTicks]; rw [hcur]; rfl
    constructor
    · intro h1; omega
    · intro _
      rw [hrem]
      dsimp [relayStep]; rw [hcur]
      dsimp [remTicks]
      omega

theorem advance_relayStep_remTicks {Prim : Type} (env : Prim → TurnChain)
    (root : RelayForm Prim) :
    ∀ (t : Nat), t < leafTurnSum env root →
      remTicks env (advance (relayStep env root) t (homeWalk env root)) =
        leafTurnSum env root - t
  | 0, _ => by
    dsimp [advance]
    rw [remTicks_homeWalk]
  | t + 1, hlt => by
    have ih := advance_relayStep_remTicks env root t (by omega)
    have h2 : 2 ≤ remTicks env (advance (relayStep env root) t (homeWalk env root)) := by omega
    have hdec := (relayStep_decrements_or_wraps env root
      (advance (relayStep env root) t (homeWalk env root))).2 h2
    change remTicks env (relayStep env root (advance (relayStep env root) t (homeWalk env root))) =
      leafTurnSum env root - (t + 1)
    omega

theorem advance_succ_apply {α : Type} (f : α → α) (t : Nat) (x : α) :
    advance f (t + 1) x = f (advance f t x) := rfl

/-- Universal relay return period theorem (`∀ Prim, env, root`):
    the number-free stack walker `relayStep` returns to `homeWalk env root` at **exact minimal
    period `T = leafTurnSum env root`** (`advance ... T = homeWalk` and `advance ... t ≠ homeWalk`
    for all `1 ≤ t < T`), contrasting sequential additive relay `T_1 + T_2` against parallel
    `lcm(T_1, T_2)` synchronization (`T_1 * T_2` when coprime). -/
theorem relay_return_period_eq_leaf_sum {Prim : Type} (env : Prim → TurnChain)
    (root : RelayForm Prim) :
    let T := leafTurnSum env root
    1 ≤ T ∧
    advance (relayStep env root) T (homeWalk env root) = homeWalk env root ∧
    (∀ t : Nat, 1 ≤ t → t < T →
      advance (relayStep env root) t (homeWalk env root) ≠ homeWalk env root) := by
  dsimp only
  have hPos := leafTurnSum_pos env root
  refine ⟨hPos, ?_, ?_⟩
  · obtain ⟨k, hk⟩ : ∃ k, leafTurnSum env root = k + 1 := ⟨leafTurnSum env root - 1, by omega⟩
    rw [hk, advance_succ_apply]
    have hremK := advance_relayStep_remTicks env root k (by omega)
    have hrem1 : remTicks env (advance (relayStep env root) k (homeWalk env root)) = 1 := by omega
    exact (relayStep_decrements_or_wraps env root _).1 hrem1
  · intro t ht1 htLt hEq
    have hremT := advance_relayStep_remTicks env root t htLt
    have hrem0 := remTicks_homeWalk env root
    rw [hEq] at hremT
    omega

/-- Binary primary alphabet (`A`, `B`) for mediant composition and structural isomer families. -/
inductive TwoPrim where
  | A : TwoPrim
  | B : TwoPrim
  deriving DecidableEq, Repr

mutual
  /-- Primary leaf composition `(b, a)` = `(count of B-leaves, count of A-leaves)`. -/
  def leafComposition : RelayForm TwoPrim → Nat × Nat
    | .prim .A => (0, 1)
    | .prim .B => (1, 0)
    | .relay f1 f2 rest =>
      let c1 := leafComposition f1
      let c2 := leafComposition f2
      let cr := listLeafComposition rest
      (c1.1 + c2.1 + cr.1, c1.2 + c2.2 + cr.2)

  def listLeafComposition : List (RelayForm TwoPrim) → Nat × Nat
    | [] => (0, 0)
    | f :: fs =>
      let cf := leafComposition f
      let cs := listLeafComposition fs
      (cf.1 + cs.1, cf.2 + cs.2)
end

/-- Binary relay concatenation `<f₁, f₂>`. -/
def combineRelay (f₁ f₂ : RelayForm TwoPrim) : RelayForm TwoPrim :=
  .relay f₁ f₂ []

mutual
  theorem leafTurnSum_eq_weighted_composition (env : TwoPrim → TurnChain) :
      ∀ (f : RelayForm TwoPrim),
        leafTurnSum env f =
          (leafComposition f).1 * turnCount (env .B) +
          (leafComposition f).2 * turnCount (env .A)
    | .prim .A => by simp [leafTurnSum, leafComposition]
    | .prim .B => by simp [leafTurnSum, leafComposition]
    | .relay f1 f2 rest => by
      have h1 := leafTurnSum_eq_weighted_composition env f1
      have h2 := leafTurnSum_eq_weighted_composition env f2
      have hr := listLeafTurnSum_eq_weighted_composition env rest
      simp only [leafTurnSum, leafComposition]
      grind

  theorem listLeafTurnSum_eq_weighted_composition (env : TwoPrim → TurnChain) :
      ∀ (fs : List (RelayForm TwoPrim)),
        listLeafTurnSum env fs =
          (listLeafComposition fs).1 * turnCount (env .B) +
          (listLeafComposition fs).2 * turnCount (env .A)
    | [] => by simp [listLeafTurnSum, listLeafComposition]
    | f :: fs => by
      have hf := leafTurnSum_eq_weighted_composition env f
      have hfs := listLeafTurnSum_eq_weighted_composition env fs
      simp only [listLeafTurnSum, listLeafComposition]
      grind
end

theorem int_unit_nat_eq_one {d : Nat} {z : Int} (h : (d : Int) * z = 1 ∨ (d : Int) * z = -1) :
    d = 1 := by
  cases d with
  | zero =>
    rcases h with h1 | h2
    · simp at h1
    · simp at h2
  | succ k =>
    cases k with
    | zero => rfl
    | succ m =>
      exfalso
      change ((m + 2 : Nat) : Int) * z = 1 ∨ ((m + 2 : Nat) : Int) * z = -1 at h
      have hm2 : (2 : Int) ≤ ((m + 2 : Nat) : Int) := by omega
      by_cases hz : 0 ≤ z
      · by_cases hz0 : z = 0
        · subst hz0
          rcases h with h1 | h2
          · simp at h1
          · simp at h2
        · have hz1 : 1 ≤ z := by omega
          have hge : (2 : Int) * 1 ≤ ((m + 2 : Nat) : Int) * z :=
            Int.mul_le_mul hm2 hz1 (by omega) (by omega)
          have hge2 : 2 ≤ ((m + 2 : Nat) : Int) * z := by simpa using hge
          rcases h with h1 | h2 <;> omega
      · have hnz1 : 1 ≤ -z := by omega
        have hge : (2 : Int) * 1 ≤ ((m + 2 : Nat) : Int) * (-z) :=
          Int.mul_le_mul hm2 hnz1 (by omega) (by omega)
        have hneg : ((m + 2 : Nat) : Int) * (-z) = - (((m + 2 : Nat) : Int) * z) := by grind
        rw [hneg] at hge
        have hle2 : ((m + 2 : Nat) : Int) * z ≤ -2 := by omega
        rcases h with h1 | h2 <;> omega

/-- Causal mediant and Stern-Brocot coprimality theorem (`∀ f₁, f₂` and `∀ a₁, b₁, a₂, b₂ : Nat`):
    1. Relay combination `<f₁, f₂>` sums primary leaf compositions `(b₁, a₁) + (b₂, a₂) = (b₁ + b₂, a₁ + a₂)`
       and sums total periods `T(<f₁, f₂>) = T(f₁) + T(f₂) = b * T_B + a * T_A`;
    2. Under Farey neighbor adjacency (`a₁ * b₂ - b₁ * a₂ = 1` in `Nat`, or bidirectional
       `|a₁ * b₂ - b₁ * a₂| = 1` in `Int`), the mediant `(b₁ + b₂, a₁ + a₂)` is coprime:
       **`Nat.Coprime (b₁ + b₂) (a₁ + a₂)`**. -/
theorem causal_mediant_and_stern_brocot_coprime
    (env : TwoPrim → TurnChain) (f₁ f₂ : RelayForm TwoPrim)
    (a₁ b₁ a₂ b₂ : Nat) :
    (leafTurnSum env (combineRelay f₁ f₂) = leafTurnSum env f₁ + leafTurnSum env f₂) ∧
    (leafComposition (combineRelay f₁ f₂) =
      ((leafComposition f₁).1 + (leafComposition f₂).1,
       (leafComposition f₁).2 + (leafComposition f₂).2)) ∧
    (leafTurnSum env (combineRelay f₁ f₂) =
      ((leafComposition f₁).1 + (leafComposition f₂).1) * turnCount (env .B) +
      ((leafComposition f₁).2 + (leafComposition f₂).2) * turnCount (env .A)) ∧
    (a₁ * b₂ - b₁ * a₂ = 1 → Nat.Coprime (b₁ + b₂) (a₁ + a₂)) ∧
    (((a₁ : Int) * (b₂ : Int) - (b₁ : Int) * (a₂ : Int)).natAbs = 1 →
      Nat.Coprime (b₁ + b₂) (a₁ + a₂)) := by
  have hMed : (((a₁ : Int) * (b₂ : Int) - (b₁ : Int) * (a₂ : Int)).natAbs = 1) →
      Nat.Coprime (b₁ + b₂) (a₁ + a₂) := by
    intro hAbs
    dsimp [Nat.Coprime]
    let d := Nat.gcd (b₁ + b₂) (a₁ + a₂)
    rcases Nat.gcd_dvd_left (b₁ + b₂) (a₁ + a₂) with ⟨k₁, hk₁⟩
    rcases Nat.gcd_dvd_right (b₁ + b₂) (a₁ + a₂) with ⟨k₂, hk₂⟩
    have hk₁Int : (b₁ : Int) + (b₂ : Int) = (d : Int) * (k₁ : Int) := by
      have hcast : ((b₁ + b₂ : Nat) : Int) = ((d * k₁ : Nat) : Int) := congrArg Int.ofNat hk₁
      rw [Int.natCast_add, Int.natCast_mul] at hcast
      exact hcast
    have hk₂Int : (a₁ : Int) + (a₂ : Int) = (d : Int) * (k₂ : Int) := by
      have hcast : ((a₁ + a₂ : Nat) : Int) = ((d * k₂ : Nat) : Int) := congrArg Int.ofNat hk₂
      rw [Int.natCast_add, Int.natCast_mul] at hcast
      exact hcast
    have hLin : (a₁ : Int) * (b₂ : Int) - (b₁ : Int) * (a₂ : Int) =
        (d : Int) * ((a₁ : Int) * (k₁ : Int) - (b₁ : Int) * (k₂ : Int)) := by grind
    have hpm : (a₁ : Int) * (b₂ : Int) - (b₁ : Int) * (a₂ : Int) = 1 ∨
               (a₁ : Int) * (b₂ : Int) - (b₁ : Int) * (a₂ : Int) = -1 := by omega
    rw [hLin] at hpm
    exact int_unit_nat_eq_one hpm
  refine ⟨by simp [combineRelay, leafTurnSum, listLeafTurnSum], ?_, ?_, ?_, hMed⟩
  · simp [combineRelay, leafComposition, listLeafComposition]
  · rw [leafTurnSum_eq_weighted_composition]
    simp [combineRelay, leafComposition, listLeafComposition]
  · intro hNat
    apply hMed
    omega

def turnChainOfPos : Nat → TurnChain
  | 0 => .lastTurn
  | 1 => .lastTurn
  | k + 2 => .nextTurn (turnChainOfPos (k + 1))

/-- Dynamic top-level share handoff trace observed directly along `relayStep` execution:
    records ticks `1 ≤ t < T` where the outermost (root) pending-share frame shrinks. -/
def rootPendingCount {Prim : Type} (w : RelayWalk Prim) : Nat :=
  match w.stack.getLast? with
  | none => 0
  | some fr => fr.length

def collectHandoffTicks {Prim : Type} (env : Prim → TurnChain) (root : RelayForm Prim) :
    Nat → Nat → RelayWalk Prim → List Nat
  | 0, _, _ => []
  | rem + 1, tick, w =>
    let wNext := relayStep env root w
    let rest := collectHandoffTicks env root rem (tick + 1) wNext
    if rootPendingCount wNext < rootPendingCount w then tick :: rest else rest

def handoffTrace {Prim : Type} (env : Prim → TurnChain) (root : RelayForm Prim) : List Nat :=
  collectHandoffTicks env root (leafTurnSum env root - 1) 1 (homeWalk env root)

def env12 : TwoPrim → TurnChain
  | .A => turnChainOfPos 1
  | .B => turnChainOfPos 2

def env23 : TwoPrim → TurnChain
  | .A => turnChainOfPos 2
  | .B => turnChainOfPos 3

def formAAAB : RelayForm TwoPrim := .relay (.prim .A) (.prim .A) [.prim .A, .prim .B]
def formABB  : RelayForm TwoPrim := .relay (.prim .A) (.prim .B) [.prim .B]
def formBAB  : RelayForm TwoPrim := .relay (.prim .B) (.prim .A) [.prim .B]
def formAB_B : RelayForm TwoPrim := .relay (.relay (.prim .A) (.prim .B) []) (.prim .B) []
def formB_AB : RelayForm TwoPrim := .relay (.prim .B) (.relay (.prim .A) (.prim .B) []) []

def isomersPeriod5 : List (RelayForm TwoPrim) :=
  [formAAAB, formABB, formBAB, formAB_B, formB_AB]

def isomersPeriod8 : List (RelayForm TwoPrim) :=
  [formABB, formBAB, formAB_B, formB_AB]

def pairwiseNeBool {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => (xs.all fun y => x != y) && pairwiseNeBool xs

theorem distinctList_of_pairwiseNeBool {α : Type} [DecidableEq α] :
    ∀ (xs : List α), pairwiseNeBool xs = true → DistinctList xs
  | [], _ => trivial
  | x :: xs, h => by
    dsimp [pairwiseNeBool] at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨hall, htail⟩
    rw [List.all_eq_true] at hall
    refine ⟨?_, distinctList_of_pairwiseNeBool xs htail⟩
    intro y hy
    have hxy := hall y hy
    simpa [bne_iff_ne] using hxy

/-- Structural isomers of equal period (`5` over `(T_A = 1, T_B = 2)` and `8` over `(T_A = 2, T_B = 3)`):
    1. All `5` forms `<A,A,A,B>`, `<A,B,B>`, `<B,A,B>`, `<<A,B>,B>`, `<B,<A,B>>` over `(1, 2)` have
       identical minimal return period `5`, yet **pairwise distinct** `handoffTrace`s
       `[[1, 2, 3], [1, 3], [2, 3], [3], [2]]`;
    2. All `4` forms `<A,B,B>`, `<B,A,B>`, `<<A,B>,B>`, `<B,<A,B>>` over `(2, 3)` have
       identical minimal return period `8`, yet **pairwise distinct** `handoffTrace`s
       `[[2, 5], [3, 5], [5], [3]]`. -/
theorem structural_isomers_5_and_8_distinct_handoff_traces :
    (∀ f ∈ isomersPeriod5,
      leafTurnSum env12 f = 5 ∧
      advance (relayStep env12 f) 5 (homeWalk env12 f) = homeWalk env12 f ∧
      ∀ t : Nat, 1 ≤ t → t < 5 →
        advance (relayStep env12 f) t (homeWalk env12 f) ≠ homeWalk env12 f) ∧
    (isomersPeriod5.map (handoffTrace env12) = [[1, 2, 3], [1, 3], [2, 3], [3], [2]]) ∧
    DistinctList (isomersPeriod5.map (handoffTrace env12)) ∧
    (∀ f ∈ isomersPeriod8,
      leafTurnSum env23 f = 8 ∧
      advance (relayStep env23 f) 8 (homeWalk env23 f) = homeWalk env23 f ∧
      ∀ t : Nat, 1 ≤ t → t < 8 →
        advance (relayStep env23 f) t (homeWalk env23 f) ≠ homeWalk env23 f) ∧
    (isomersPeriod8.map (handoffTrace env23) = [[2, 5], [3, 5], [5], [3]]) ∧
    DistinctList (isomersPeriod8.map (handoffTrace env23)) := by
  refine ⟨?_, by decide, distinctList_of_pairwiseNeBool _ (by decide),
          ?_, by decide, distinctList_of_pairwiseNeBool _ (by decide)⟩
  · intro f hf
    have hPerBool : (isomersPeriod5.all fun g => leafTurnSum env12 g == 5) = true := by decide
    rw [List.all_eq_true] at hPerBool
    have h5 : leafTurnSum env12 f = 5 := by simpa [beq_iff_eq] using hPerBool f hf
    rcases relay_return_period_eq_leaf_sum env12 f with ⟨_, hRet, hMin⟩
    rw [h5] at hRet hMin
    exact ⟨h5, hRet, hMin⟩
  · intro f hf
    have hPerBool : (isomersPeriod8.all fun g => leafTurnSum env23 g == 8) = true := by decide
    rw [List.all_eq_true] at hPerBool
    have h8 : leafTurnSum env23 f = 8 := by simpa [beq_iff_eq] using hPerBool f hf
    rcases relay_return_period_eq_leaf_sum env23 f with ⟨_, hRet, hMin⟩
    rw [h8] at hRet hMin
    exact ⟨h8, hRet, hMin⟩

/-- Shared DAG form table entry: either a unit primary root or a composite node referencing child IDs. -/
inductive FormTableEntry where
  | primUnit  : FormTableEntry
  | composite : List Nat → FormTableEntry
  deriving DecidableEq, Repr

/-- Canonical doubling tower of depth `d`: node `0` is `primUnit`, and for each `k < d`,
    node `k + 1` is `composite [k, k]` (reusing child `k` twice with `keepers(k) ≥ 2`). -/
def doublingTowerTable : Nat → List FormTableEntry
  | 0 => [.primUnit]
  | d + 1 => doublingTowerTable d ++ [.composite [d, d]]

def entryShareSlots : FormTableEntry → Nat
  | .primUnit => 0
  | .composite ch => ch.length

def tableShareSlots : List FormTableEntry → Nat
  | [] => 0
  | e :: es => entryShareSlots e + tableShareSlots es

/-- Unfolded relay tree of the canonical doubling tower of depth `d`. -/
def doublingRelayTree : Nat → RelayForm Unit
  | 0 => .prim ()
  | d + 1 => .relay (doublingRelayTree d) (doublingRelayTree d) []

def unitTurnEnv : Unit → TurnChain := fun _ => .lastTurn

/-- Count how many composite parent share-references point to node `target` in `table`. -/
def parentShareRefs (target : Nat) : List FormTableEntry → Nat
  | [] => 0
  | .primUnit :: es => parentShareRefs target es
  | .composite ch :: es => (ch.filter (· == target)).length + parentShareRefs target es

theorem tableShareSlots_append : ∀ (xs ys : List FormTableEntry),
    tableShareSlots (xs ++ ys) = tableShareSlots xs + tableShareSlots ys
  | [], _ => by simp [tableShareSlots]
  | x :: xs, ys => by
    simp only [List.cons_append, tableShareSlots, tableShareSlots_append xs ys]
    omega

theorem parentShareRefs_append (target : Nat) : ∀ (xs ys : List FormTableEntry),
    parentShareRefs target (xs ++ ys) = parentShareRefs target xs + parentShareRefs target ys
  | [], _ => by simp [parentShareRefs]
  | .primUnit :: xs, ys => by simp [parentShareRefs, parentShareRefs_append target xs ys]
  | .composite ch :: xs, ys => by
    simp only [List.cons_append, parentShareRefs, parentShareRefs_append target xs ys]
    omega

theorem parentShareRefs_gt_len : ∀ (d target : Nat),
    d < target → parentShareRefs target (doublingTowerTable d) = 0
  | 0, target, hlt => by simp [doublingTowerTable, parentShareRefs]
  | d + 1, target, hlt => by
    simp only [doublingTowerTable, parentShareRefs_append]
    have ih := parentShareRefs_gt_len d target (by omega)
    have hne : (d == target) = false := by
      cases hdt : d == target with
      | false => rfl
      | true => have heq : d = target := beq_iff_eq.mp hdt; omega
    simp [parentShareRefs, ih, hne]

theorem doubling_parentShareRefs_exact : ∀ (d k : Nat),
    k < d → parentShareRefs k (doublingTowerTable d) = 2
  | 0, _, hk => by omega
  | d + 1, k, hk => by
    simp only [doublingTowerTable, parentShareRefs_append]
    by_cases hkd : k < d
    · have ih := doubling_parentShareRefs_exact d k hkd
      have hne : (d == k) = false := by
        cases hdk : d == k with
        | false => rfl
        | true => have heq : d = k := beq_iff_eq.mp hdk; omega
      simp [parentShareRefs, ih, hne]
    · have hkeq : k = d := by omega
      subst hkeq
      have h0 := parentShareRefs_gt_len k (k + 1) (by omega)
      -- Wait: in `doublingTowerTable k`, `k` has no parent above it yet:
      have hNoParentYet : ∀ m : Nat, parentShareRefs m (doublingTowerTable m) = 0 := by
        intro m
        cases m with
        | zero => rfl
        | succ m' =>
          simp only [doublingTowerTable, parentShareRefs_append]
          have hm1 := parentShareRefs_gt_len m' (m' + 1) (by omega)
          have hne : (m' == m' + 1) = false := by
            cases h : m' == m' + 1 with
            | false => rfl
            | true => have := beq_iff_eq.mp h; omega
          simp [parentShareRefs, hm1, hne]
      rw [hNoParentYet k]
      simp [parentShareRefs]

/-- Reference compression in subform links (`L_d = 2 * d` subform references, not bits, `∀ d : Nat`):
    1. `doublingTowerTable d` stores **exact `2 * d` subform references** (`d + 1` entries total);
    2. Every shared internal level `k < d` has **`parentShareRefs = 2 > 1`**;
    3. Its unfolded relay form `doublingRelayTree d` has **exact minimal return period `T_d = 2^d`**. -/
theorem doubling_tower_exponential_compression (d : Nat) :
    tableShareSlots (doublingTowerTable d) = 2 * d ∧
    (doublingTowerTable d).length = d + 1 ∧
    (∀ k : Nat, k < d → parentShareRefs k (doublingTowerTable d) = 2) ∧
    leafTurnSum unitTurnEnv (doublingRelayTree d) = 2 ^ d ∧
    advance (relayStep unitTurnEnv (doublingRelayTree d)) (2 ^ d)
      (homeWalk unitTurnEnv (doublingRelayTree d)) =
        homeWalk unitTurnEnv (doublingRelayTree d) ∧
    (∀ t : Nat, 1 ≤ t → t < 2 ^ d →
      advance (relayStep unitTurnEnv (doublingRelayTree d)) t
        (homeWalk unitTurnEnv (doublingRelayTree d)) ≠
          homeWalk unitTurnEnv (doublingRelayTree d)) := by
  have hSlots : ∀ m : Nat, tableShareSlots (doublingTowerTable m) = 2 * m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [doublingTowerTable, tableShareSlots_append, ih, tableShareSlots,
                 entryShareSlots, List.length_cons, List.length_nil]
      omega
  have hLen : ∀ m : Nat, (doublingTowerTable m).length = m + 1 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [doublingTowerTable, List.length_append, ih, List.length_cons, List.length_nil]
  have hSum : ∀ m : Nat, leafTurnSum unitTurnEnv (doublingRelayTree m) = 2 ^ m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [doublingRelayTree, leafTurnSum, listLeafTurnSum, ih, Nat.pow_succ]
      omega
  rcases relay_return_period_eq_leaf_sum unitTurnEnv (doublingRelayTree d) with ⟨_, hRet, hMin⟩
  rw [hSum d] at hRet hMin
  exact ⟨hSlots d, hLen d, fun k hk => doubling_parentShareRefs_exact d k hk,
         hSum d, hRet, hMin⟩

def initTowerStand (d : Nat) : RelayWalk Unit :=
  homeWalk unitTurnEnv (doublingRelayTree d)

/-- Recursive `d`-step depth descent computing the stack frames of `doublingRelayTree d` at step `k`
    (performing exact `rem` recursive descent steps, without unfolding `2^d` transitions). -/
def fastTowerFramesAux : (rem : Nat) → (lvl : Nat) → Nat → List (List (RelayForm Unit))
  | 0, _, _ => []
  | rem + 1, lvl, k =>
    (if k % 2 == 0 then [doublingRelayTree lvl] else []) ::
      fastTowerFramesAux rem (lvl + 1) (k / 2)

/-- Direct `d`-step depth-descent evaluation of the quiet doubling tower stand at step `k`. -/
def fastTowerStand (d k : Nat) : RelayWalk Unit :=
  { cur := .lastTurn, stack := fastTowerFramesAux d 0 k }

theorem fastTowerFramesAux_length : ∀ (rem lvl k : Nat),
    (fastTowerFramesAux rem lvl k).length = rem
  | 0, _, _ => rfl
  | rem + 1, lvl, k => by
    dsimp [fastTowerFramesAux, List.length]
    rw [fastTowerFramesAux_length rem (lvl + 1) (k / 2)]

theorem fastTowerFramesAux_zero_snoc : ∀ (m lvl : Nat),
    fastTowerFramesAux m lvl 0 ++ [[doublingRelayTree (lvl + m)]] =
      fastTowerFramesAux (m + 1) lvl 0
  | 0, lvl => by
    have hadd : lvl + 0 = lvl := Nat.add_zero lvl
    rw [hadd]
    rfl
  | m + 1, lvl => by
    dsimp [fastTowerFramesAux]
    have hshift : lvl + (m + 1) = (lvl + 1) + m := by omega
    rw [hshift, fastTowerFramesAux_zero_snoc m (lvl + 1)]
    rfl

theorem enterForm_doublingRelayTree : ∀ (m : Nat) (frames : List (List (RelayForm Unit))),
    enterForm unitTurnEnv (doublingRelayTree m) frames =
      { cur := .lastTurn, stack := fastTowerFramesAux m 0 0 ++ frames }
  | 0, frames => rfl
  | m + 1, frames => by
    dsimp [doublingRelayTree, enterForm]
    rw [enterForm_doublingRelayTree m ([doublingRelayTree m] :: frames)]
    have hcons : ([doublingRelayTree m] :: frames) = [[doublingRelayTree (0 + m)]] ++ frames := by
      simp
    rw [hcons, ← List.append_assoc, fastTowerFramesAux_zero_snoc m 0]

theorem initTowerStand_eq_fast_zero (d : Nat) :
    initTowerStand d = fastTowerStand d 0 := by
  dsimp [initTowerStand, homeWalk, fastTowerStand]
  rw [enterForm_doublingRelayTree d [], List.append_nil]

theorem climbAndHandoff_fastTowerFramesAux (d : Nat) :
    ∀ (rem lvl q : Nat),
      lvl + rem = d →
      climbAndHandoff unitTurnEnv (doublingRelayTree d) (fastTowerFramesAux rem lvl q) =
        { cur := .lastTurn
          stack := fastTowerFramesAux lvl 0 0 ++ fastTowerFramesAux rem lvl (q + 1) }
  | 0, lvl, q, hsum => by
    have hlvl : lvl = d := by omega
    subst hlvl
    dsimp [fastTowerFramesAux, climbAndHandoff, homeWalk]
    rw [enterForm_doublingRelayTree lvl []]
  | rem + 1, lvl, q, hsum => by
    have hmod : q % 2 = 0 ∨ q % 2 = 1 := by omega
    rcases hmod with hEven | hOdd
    · have hq0 : (q % 2 == 0) = true := beq_iff_eq.mpr hEven
      have hq1 : ((q + 1) % 2 == 0) = false := by
        have hm1 : (q + 1) % 2 = 1 := by omega
        rw [hm1]; rfl
      have hdivEq : (q + 1) / 2 = q / 2 := by omega
      dsimp [fastTowerFramesAux]
      rw [hq0, hq1, hdivEq]
      simp only [↓reduceIte]
      dsimp [climbAndHandoff]
      rw [enterForm_doublingRelayTree lvl ([] :: fastTowerFramesAux rem (lvl + 1) (q / 2))]
    · have hq0 : (q % 2 == 0) = false := by rw [hOdd]; rfl
      have hq1 : ((q + 1) % 2 == 0) = true := by
        have hm0 : (q + 1) % 2 = 0 := by omega
        exact beq_iff_eq.mpr hm0
      have hdivSucc : (q + 1) / 2 = q / 2 + 1 := by omega
      dsimp [fastTowerFramesAux]
      rw [hq0, hq1, hdivSucc]
      simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp [climbAndHandoff]
      rw [climbAndHandoff_fastTowerFramesAux d rem (lvl + 1) (q / 2) (by omega)]
      have hsnoc := fastTowerFramesAux_zero_snoc lvl 0
      simp only [Nat.zero_add] at hsnoc
      rw [← hsnoc, List.append_assoc]
      rfl

theorem relayStep_fastTowerStand (d k : Nat) :
    relayStep unitTurnEnv (doublingRelayTree d) (fastTowerStand d k) =
      fastTowerStand d (k + 1) := by
  dsimp [fastTowerStand, relayStep]
  have h := climbAndHandoff_fastTowerFramesAux d d 0 k (by omega)
  simpa [fastTowerFramesAux] using h

/-- Exact `d`-step depth-descent theorem (`∀ d, k : Nat`):
    `fastTowerStand d k` builds its `d`-frame stand in `d` recursive steps and equals
    `advance (relayStep unitTurnEnv (doublingRelayTree d)) k (initTowerStand d)` for **all** `d, k : Nat`. -/
theorem fast_tower_stand_eq_advance (d k : Nat) :
    (fastTowerStand d k).stack.length = d ∧
    fastTowerStand d k =
      advance (relayStep unitTurnEnv (doublingRelayTree d)) k (initTowerStand d) := by
  refine ⟨fastTowerFramesAux_length d 0 k, ?_⟩
  induction k with
  | zero =>
    dsimp [advance]
    exact (initTowerStand_eq_fast_zero d).symm
  | succ k ih =>
    dsimp [advance]
    rw [← ih, relayStep_fastTowerStand d k]

-- ============================================================================
-- 2. Ownership DAG Acyclicity Under Birth & Three-Mode Cascade Reclamation
-- ============================================================================

/-- Dynamic arena separating structural `ownershipEdges` (immutable subform shares assigned at
    form closure) from arbitrary `interactionEdges` (which may contain self-loops and cycles). -/
structure OwnershipInteractionArena where
  nextId           : Nat
  live             : Nat → Bool
  ownershipEdges   : Nat → List Nat
  interactionEdges : List (Nat × Nat)

def emptyArena : OwnershipInteractionArena :=
  { nextId := 0
    live := fun _ => false
    ownershipEdges := fun _ => []
    interactionEdges := [] }

/-- Arena transitions:
    - `birth shares`: closes a new form at `nextId` iff all `shares` are currently live,
      fixing `ownershipEdges nextId := shares` without mutating any existing node's shares;
    - `reclaim u`: marks `u` non-live without mutating `ownershipEdges`;
    - `interact u v`: adds a possibly cyclic interaction edge `(u, v)` without mutating `ownershipEdges`. -/
inductive ArenaOp where
  | birth    (shares : List Nat) : ArenaOp
  | reclaim  (u : Nat)           : ArenaOp
  | interact (u v : Nat)         : ArenaOp

def stepArena (st : OwnershipInteractionArena) : ArenaOp → OwnershipInteractionArena
  | .birth shares =>
    if shares.all st.live then
      let id := st.nextId
      { nextId := id + 1
        live := fun x => if x = id then true else st.live x
        ownershipEdges := fun x => if x = id then shares else st.ownershipEdges x
        interactionEdges := st.interactionEdges }
    else
      st
  | .reclaim u =>
    if (List.range st.nextId).all (fun p => !st.live p || !(st.ownershipEdges p).contains u) then
      { st with live := fun x => if x = u then false else st.live x }
    else
      st
  | .interact u v =>
    { st with interactionEdges := (u, v) :: st.interactionEdges }

def runArena : OwnershipInteractionArena → List ArenaOp → OwnershipInteractionArena
  | st, [] => st
  | st, op :: ops => runArena (stepArena st op) ops

/-- Non-empty directed ownership path `u →⁺ v` along `ownershipEdges`. -/
inductive OwnershipPlus (edges : Nat → List Nat) : Nat → Nat → Prop where
  | single {u v : Nat} : v ∈ edges u → OwnershipPlus edges u v
  | step   {u w v : Nat} : w ∈ edges u → OwnershipPlus edges w v → OwnershipPlus edges u v

def ArenaBirthOrderInv (st : OwnershipInteractionArena) : Prop :=
  (∀ u : Nat, st.live u = true → u < st.nextId) ∧
  (∀ u w : Nat, w ∈ st.ownershipEdges u → w < u ∧ u < st.nextId)

theorem stepArena_preserves_birthOrder (st : OwnershipInteractionArena) (op : ArenaOp)
    (hInv : ArenaBirthOrderInv st) :
    ArenaBirthOrderInv (stepArena st op) := by
  rcases hInv with ⟨hLiveLt, hEdgeLt⟩
  cases op with
  | birth shares =>
    dsimp [stepArena]
    by_cases hAll : shares.all st.live = true
    · simp only [hAll, ↓reduceIte]
      rw [List.all_eq_true] at hAll
      refine ⟨?_, ?_⟩
      · intro u hu
        dsimp only at hu ⊢
        by_cases hui : u = st.nextId
        · subst hui; omega
        · simp only [hui, ↓reduceIte] at hu
          have := hLiveLt u hu; omega
      · intro u w hw
        dsimp only at hw ⊢
        by_cases hui : u = st.nextId
        · subst hui
          simp only [↓reduceIte] at hw
          exact ⟨hLiveLt w (hAll w hw), by omega⟩
        · simp only [hui, ↓reduceIte] at hw
          rcases hEdgeLt u w hw with ⟨hwu, hun⟩
          exact ⟨hwu, by omega⟩
    · simp only [hAll, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hLiveLt, hEdgeLt⟩
  | reclaim u =>
    dsimp [stepArena]
    by_cases hUnkept :
        ((List.range st.nextId).all (fun p => !st.live p || !(st.ownershipEdges p).contains u)) = true
    · simp only [hUnkept, ↓reduceIte]
      refine ⟨?_, hEdgeLt⟩
      intro x hx
      dsimp only at hx
      by_cases hxu : x = u
      · subst hxu; simp at hx
      · simp only [hxu, ↓reduceIte] at hx
        exact hLiveLt x hx
    · simp only [hUnkept, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hLiveLt, hEdgeLt⟩
  | interact u v =>
    exact ⟨hLiveLt, hEdgeLt⟩

theorem runArena_preserves_birthOrder :
    ∀ (ops : List ArenaOp) (st : OwnershipInteractionArena),
      ArenaBirthOrderInv st → ArenaBirthOrderInv (runArena st ops)
  | [], _, hInv => hInv
  | op :: ops, st, hInv =>
    runArena_preserves_birthOrder ops (stepArena st op)
      (stepArena_preserves_birthOrder st op hInv)

theorem ownershipPlus_strict_lt {edges : Nat → List Nat}
    (hLt : ∀ u w : Nat, w ∈ edges u → w < u) :
    ∀ {u v : Nat}, OwnershipPlus edges u v → v < u
  | _, _, .single hw => hLt _ _ hw
  | _, _, .step hwu hrest => Nat.lt_trans (ownershipPlus_strict_lt hLt hrest) (hLt _ _ hwu)

/-- Universal ownership-DAG preservation theorem (`∀ ops : List ArenaOp`):
    starting from `emptyArena`, after **any** sequence of births, reclamations, and arbitrary
    (even mutually cyclic) interaction edges:
    1. Every ownership edge `w ∈ ownershipEdges u` strictly obeys birth order `w < u`;
    2. Every non-empty ownership path `OwnershipPlus` obeys `v < u`, excluding all self-loops
       `¬ OwnershipPlus ... u u` and mutual retention cycles;
    3. Explicit witness sequence `cyclicInteractOps` exhibits a mutual 2-cycle `(0, 1), (1, 0)`
       in `interactionEdges` while `ownershipEdges` remains strictly acyclic (`0 < 1 < 2`). -/
theorem ownership_dag_preserved_under_birth (ops : List ArenaOp) :
    let st := runArena emptyArena ops
    let cyclicOps : List ArenaOp :=
      [.birth [], .birth [0], .birth [0, 1], .interact 0 1, .interact 1 0]
    let stCyc := runArena emptyArena cyclicOps
    (∀ u w : Nat, w ∈ st.ownershipEdges u → w < u) ∧
    (∀ u v : Nat, OwnershipPlus st.ownershipEdges u v → v < u) ∧
    (∀ u : Nat, ¬ OwnershipPlus st.ownershipEdges u u) ∧
    (∀ u v : Nat, ¬ (OwnershipPlus st.ownershipEdges u v ∧ OwnershipPlus st.ownershipEdges v u)) ∧
    ((0, 1) ∈ stCyc.interactionEdges ∧ (1, 0) ∈ stCyc.interactionEdges ∧
     ∀ u : Nat, ¬ OwnershipPlus stCyc.ownershipEdges u u) := by
  have hEmptyInv : ArenaBirthOrderInv emptyArena :=
    ⟨(fun _ h => nomatch h), (fun _ _ h => nomatch h)⟩
  have hInv := runArena_preserves_birthOrder ops emptyArena hEmptyInv
  have hInvCyc := runArena_preserves_birthOrder
    [.birth [], .birth [0], .birth [0, 1], .interact 0 1, .interact 1 0] emptyArena hEmptyInv
  have hEdge : ∀ u w : Nat, w ∈ (runArena emptyArena ops).ownershipEdges u → w < u :=
    fun u w hw => (hInv.2 u w hw).1
  have hPlus : ∀ u v : Nat, OwnershipPlus (runArena emptyArena ops).ownershipEdges u v → v < u :=
    fun _ _ hp => ownershipPlus_strict_lt hEdge hp
  refine ⟨hEdge, hPlus, ?_, ?_, ?_⟩
  · intro u huu
    have := hPlus u u huu; omega
  · rintro u v ⟨huv, hvu⟩
    have h1 := hPlus u v huv
    have h2 := hPlus v u hvu
    omega
  · refine ⟨by decide, by decide, ?_⟩
    intro u huu
    have hlt := ownershipPlus_strict_lt (fun a b hab => (hInvCyc.2 a b hab).1) huu
    omega

/-- Directed share reachability path `u →* v` in a composite-form table `shares : Fin n → List (Fin n)`. -/
inductive SharePath {n : Nat} (shares : Fin n → List (Fin n)) : Fin n → Fin n → Prop where
  | refl (u : Fin n) : SharePath shares u u
  | edge {u w v : Fin n} : w ∈ shares u → SharePath shares w v → SharePath shares u v

theorem sharePath_snoc {n : Nat} {shares : Fin n → List (Fin n)} :
    ∀ {u p v : Fin n}, SharePath shares u p → v ∈ shares p → SharePath shares u v
  | _, _, _, .refl _, hvp => .edge hvp (.refl _)
  | _, _, _, .edge huw hwp, hvp => .edge huw (sharePath_snoc hwp hvp)

/-- Reachability of `v` from the active root retention set `roots`. -/
def RootReachable {n : Nat} (shares : Fin n → List (Fin n)) (roots : List (Fin n)) (v : Fin n) : Prop :=
  ∃ r ∈ roots, SharePath shares r v

/-- Three structural memory modes of a live form `v` relative to retention roots `roots`:
    - `IsActive`: directly held in `roots` (`v ∈ R`);
    - `IsLatent`: not in `roots`, yet reachable along share edges from some `r ∈ R`;
    - `IsReclaimable`: unreachable from `roots`. -/
def IsActive {n : Nat} (roots : List (Fin n)) (live : Fin n → Bool) (v : Fin n) : Prop :=
  live v = true ∧ v ∈ roots

def IsLatent {n : Nat} (shares : Fin n → List (Fin n)) (roots : List (Fin n))
    (live : Fin n → Bool) (v : Fin n) : Prop :=
  live v = true ∧ v ∉ roots ∧ RootReachable shares roots v

def IsReclaimable {n : Nat} (shares : Fin n → List (Fin n)) (roots : List (Fin n))
    (live : Fin n → Bool) (v : Fin n) : Prop :=
  live v = true ∧ ¬ RootReachable shares roots v

/-- Exact three-mode partition theorem (`∀ n, shares, roots, live, v`):
    the live forms split into three **exhaustive and pairwise disjoint** classes
    `IsActive`, `IsLatent`, and `IsReclaimable`. -/
theorem three_memory_modes_partition {n : Nat}
    (shares : Fin n → List (Fin n)) (roots : List (Fin n))
    (live : Fin n → Bool) (v : Fin n) :
    (live v = true ↔
      IsActive roots live v ∨ IsLatent shares roots live v ∨ IsReclaimable shares roots live v) ∧
    ¬ (IsActive roots live v ∧ IsLatent shares roots live v) ∧
    ¬ (IsActive roots live v ∧ IsReclaimable shares roots live v) ∧
    ¬ (IsLatent shares roots live v ∧ IsReclaimable shares roots live v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro hv
      by_cases hInR : v ∈ roots
      · exact Or.inl ⟨hv, hInR⟩
      · cases Classical.em (RootReachable shares roots v) with
        | inl hReach => exact Or.inr (Or.inl ⟨hv, hInR, hReach⟩)
        | inr hUnreach => exact Or.inr (Or.inr ⟨hv, hUnreach⟩)
    · rintro (⟨hv, _⟩ | ⟨hv, _, _⟩ | ⟨hv, _⟩) <;> exact hv
  · rintro ⟨⟨_, hInR⟩, ⟨_, hNotR, _⟩⟩
    exact hNotR hInR
  · rintro ⟨⟨_, hInR⟩, ⟨_, hUnreach⟩⟩
    exact hUnreach ⟨v, hInR, .refl v⟩
  · rintro ⟨⟨_, _, hReach⟩, ⟨_, hUnreach⟩⟩
    exact hUnreach hReach

def countOcc {α : Type} [DecidableEq α] (x : α) : List α → Nat
  | [] => 0
  | y :: ys => (if y = x then 1 else 0) + countOcc x ys

theorem countOcc_pos_iff_mem {α : Type} [DecidableEq α] (x : α) :
    ∀ (xs : List α), 0 < countOcc x xs ↔ x ∈ xs
  | [] => by simp [countOcc]
  | y :: ys => by
    dsimp [countOcc]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte, List.mem_cons, true_or, iff_true]
      omega
    · simp only [hyx, ↓reduceIte, Nat.zero_add, List.mem_cons]
      rw [countOcc_pos_iff_mem x ys]
      constructor
      · intro hm; exact Or.inr hm
      · rintro (rfl | hm)
        · exact False.elim (hyx (Eq.refl _))
        · exact hm

def sumListNat {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | x :: xs, f => f x + sumListNat xs f

theorem sumListNat_pos_iff {α : Type} :
    ∀ (xs : List α) (f : α → Nat), 0 < sumListNat xs f ↔ ∃ x ∈ xs, 0 < f x
  | [], _ => by simp [sumListNat]
  | x :: xs, f => by
    dsimp [sumListNat]
    constructor
    · intro hpos
      by_cases hfx : 0 < f x
      · exact ⟨x, List.Mem.head xs, hfx⟩
      · have hrest : 0 < sumListNat xs f := by omega
        rcases (sumListNat_pos_iff xs f).mp hrest with ⟨y, hy, hfy⟩
        exact ⟨y, List.Mem.tail x hy, hfy⟩
    · rintro ⟨y, hy, hfy⟩
      simp only [List.mem_cons] at hy
      rcases hy with rfl | htail
      · omega
      · have hrest : 0 < sumListNat xs f := (sumListNat_pos_iff xs f).mpr ⟨y, htail, hfy⟩
        omega

/-- Reference count `keepers(v)` = occurrences of `v` in `roots` + occurrences of `v` in `shares u`
    over all currently live composite parents `u`. -/
def exactKeepers {n : Nat} (shares : Fin n → List (Fin n)) (roots : List (Fin n))
    (live : Fin n → Bool) (v : Fin n) : Nat :=
  countOcc v roots + sumListNat (finList n) (fun u => if live u then countOcc v (shares u) else 0)

/-- Runtime state of local reference-counted memory (no timestamps or `TTL`). -/
structure CascadeState (n : Nat) where
  live    : Fin n → Bool
  keepers : Fin n → Nat

def initCascadeState {n : Nat} (shares : Fin n → List (Fin n)) (roots : List (Fin n))
    (live₀ : Fin n → Bool) : CascadeState n :=
  { live := live₀, keepers := exactKeepers shares roots live₀ }

/-- Local child-keeper decrement along `shares u` when `u` is reclaimed. -/
def decShareKeepers {n : Nat} : List (Fin n) → (Fin n → Nat) → (Fin n → Nat)
  | [], k => k
  | w :: ws, k =>
    let k' := decShareKeepers ws k
    fun v => if v = w then k' v - 1 else k' v

theorem decShareKeepers_eq_sub_countOcc {n : Nat} :
    ∀ (ws : List (Fin n)) (k : Fin n → Nat) (v : Fin n),
      decShareKeepers ws k v = k v - countOcc v ws
  | [], k, v => by simp [decShareKeepers, countOcc]
  | w :: ws, k, v => by
    dsimp [decShareKeepers, countOcc]
    rw [decShareKeepers_eq_sub_countOcc ws k v]
    by_cases hvw : v = w
    · subst hvw
      simp only [↓reduceIte]
      omega
    · have hwv : w ≠ v := fun h => hvw h.symm
      simp only [hvw, hwv, ↓reduceIte, Nat.zero_add]

/-- Single local reclamation step at candidate node `u`:
    acts **only** if `st.live u = true` and `st.keepers u = 0`, unmarking `u` and locally
    decrementing `keepers` along `shares u`. -/
def reclaimStep {n : Nat} (shares : Fin n → List (Fin n))
    (st : CascadeState n) (u : Fin n) : CascadeState n :=
  if st.live u && (st.keepers u == 0) then
    { live := fun x => if x = u then false else st.live x
      keepers := decShareKeepers (shares u) st.keepers }
  else
    st

/-- Execute reclamation steps along an arbitrary candidate schedule `sched`. -/
def runCascadeSchedule {n : Nat} (shares : Fin n → List (Fin n))
    (st : CascadeState n) : List (Fin n) → CascadeState n
  | [] => st
  | u :: us => runCascadeSchedule shares (reclaimStep shares st u) us

/-- Pick the first currently reclaimable node (`live u && keepers u == 0`), if any. -/
def pickZeroKeeper {n : Nat} (st : CascadeState n) : Option (Fin n) :=
  (finList n).find? (fun u => st.live u && (st.keepers u == 0))

/-- Canonical deterministic exhaustive cascade `releaseCascade` (bounded by total node count `n`,
    with zero `TTL` timers or eviction heuristics). -/
def releaseCascadeLoop {n : Nat} (shares : Fin n → List (Fin n)) :
    Nat → CascadeState n → CascadeState n
  | 0, st => st
  | fuel + 1, st =>
    match pickZeroKeeper st with
    | none => st
    | some u => releaseCascadeLoop shares fuel (reclaimStep shares st u)

def releaseCascade {n : Nat} (shares : Fin n → List (Fin n))
    (st : CascadeState n) : CascadeState n :=
  releaseCascadeLoop shares n st

/-- Quiescence predicate: no remaining live node has `keepers = 0`. -/
def CascadeQuiescent {n : Nat} (st : CascadeState n) : Prop :=
  ∀ v : Fin n, st.live v = true → 0 < st.keepers v

/-- Structural invariants preserved by **every** `reclaimStep`:
    1. `keepers` agrees identically with `exactKeepers shares roots st.live`;
    2. `st.live` is subset of `live₀`;
    3. `0` dangling share references (`st.live p = true ∧ w ∈ shares p → st.live w = true`);
    4. Every `RootReachable` form (`Active ∪ Latent`) remains live. -/
def CascadeInvariant {n : Nat} (shares : Fin n → List (Fin n)) (roots : List (Fin n))
    (live₀ : Fin n → Bool) (st : CascadeState n) : Prop :=
  (∀ v : Fin n, st.keepers v = exactKeepers shares roots st.live v) ∧
  (∀ v : Fin n, st.live v = true → live₀ v = true) ∧
  (∀ p w : Fin n, st.live p = true → w ∈ shares p → st.live w = true) ∧
  (∀ v : Fin n, RootReachable shares roots v → st.live v = true)

theorem sumListNat_deactivate_unique {α : Type} [DecidableEq α] (u : α) (f : α → Nat) :
    ∀ (xs : List α) (live : α → Bool),
      DistinctList xs →
      u ∈ xs →
      live u = true →
      sumListNat xs (fun x => if live x then f x else 0) =
        f u + sumListNat xs (fun x => if (if x = u then false else live x) then f x else 0)
  | [], _, _, hmem, _ => nomatch hmem
  | x :: xs, live, ⟨hxNe, hdXs⟩, hmem, hlu => by
    dsimp [sumListNat]
    simp only [List.mem_cons] at hmem
    by_cases hxu : x = u
    · subst hxu
      have hRestEq :
          sumListNat xs (fun y => if live y then f y else 0) =
          sumListNat xs (fun y => if (if y = x then false else live y) then f y else 0) := by
        clear hmem
        induction xs with
        | nil => rfl
        | cons y ys ih =>
          have hyx : y ≠ x := fun h => hxNe y (List.Mem.head ys) h.symm
          have ih' := ih
            (fun z hz => hxNe z (List.Mem.tail y hz))
            hdXs.2
          dsimp [sumListNat]
          simp only [hyx, ↓reduceIte]
          omega
      simp only [hlu, ↓reduceIte, Bool.false_eq_true]
      omega
    · rcases hmem with rfl | htail
      · exact False.elim (hxu rfl)
      · have ih := sumListNat_deactivate_unique u f xs live hdXs htail hlu
        simp only [hxu, ↓reduceIte]
        omega

theorem sharePath_avoids_unkept {n : Nat}
    {shares : Fin n → List (Fin n)} {live : Fin n → Bool} {u : Fin n}
    (hClosed : ∀ p w : Fin n, live p = true → w ∈ shares p → live w = true)
    (hNoLiveParent : ∀ p : Fin n, live p = true → u ∉ shares p) :
    ∀ {a b : Fin n}, SharePath shares a b → live a = true → a ≠ u → b ≠ u
  | _, _, .refl _, _, hau => hau
  | x, _, @SharePath.edge _ _ _ w _ hxw hwy, hxLive, _ => by
    have hwu : w ≠ u := fun heq => by subst heq; exact hNoLiveParent x hxLive hxw
    exact sharePath_avoids_unkept hClosed hNoLiveParent hwy (hClosed x w hxLive hxw) hwu

theorem reclaimStep_preserves_invariant {n : Nat}
    (shares : Fin n → List (Fin n)) (roots : List (Fin n)) (live₀ : Fin n → Bool)
    (st : CascadeState n) (u : Fin n)
    (hInv : CascadeInvariant shares roots live₀ st) :
    CascadeInvariant shares roots live₀ (reclaimStep shares st u) := by
  dsimp [reclaimStep]
  by_cases hfire : (st.live u && (st.keepers u == 0)) = true
  · simp only [hfire, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq] at hfire
    rcases hfire with ⟨hLiveU, hKeepU0⟩
    rcases hInv with ⟨hKeepEq, hSub, hClosed, hReachLive⟩
    have hExactU0 : exactKeepers shares roots st.live u = 0 := by
      rw [← hKeepEq u]; exact hKeepU0
    have hNotInRoots : u ∉ roots := by
      intro hInR
      have hcPos : 0 < countOcc u roots := (countOcc_pos_iff_mem u roots).mpr hInR
      dsimp [exactKeepers] at hExactU0
      omega
    have hNoLiveParent : ∀ p : Fin n, st.live p = true → u ∉ shares p := by
      intro p hpLive huInP
      have hcPos : 0 < countOcc u (shares p) := (countOcc_pos_iff_mem u (shares p)).mpr huInP
      have hSumPos : 0 < sumListNat (finList n)
          (fun x => if st.live x then countOcc u (shares x) else 0) :=
        (sumListNat_pos_iff (finList n) _).mpr ⟨p, mem_finList p, by simp [hpLive, hcPos]⟩
      dsimp [exactKeepers] at hExactU0
      omega
    have hNotReachU : ¬ RootReachable shares roots u := by
      rintro ⟨r, hrMem, hPath⟩
      have hru : r ≠ u := fun heq => by subst heq; exact hNotInRoots hrMem
      have hrLive : st.live r = true := hReachLive r ⟨r, hrMem, .refl r⟩
      exact sharePath_avoids_unkept hClosed hNoLiveParent hPath hrLive hru rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v
      dsimp only
      rw [decShareKeepers_eq_sub_countOcc, hKeepEq v]
      dsimp [exactKeepers]
      have hSplit := sumListNat_deactivate_unique u (fun x => countOcc v (shares x))
        (finList n) st.live (distinctList_finList n) (mem_finList u) hLiveU
      omega
    · intro v hv
      by_cases hvu : v = u
      · subst hvu; simp at hv
      · simp only [hvu, ↓reduceIte] at hv
        exact hSub v hv
    · intro p w hp hwp
      by_cases hpu : p = u
      · subst hpu; simp at hp
      · simp only [hpu, ↓reduceIte] at hp
        have hwu : w ≠ u := fun heq => by subst heq; exact hNoLiveParent p hp hwp
        simp only [hwu, ↓reduceIte]
        exact hClosed p w hp hwp
    · intro v hvReach
      have hvu : v ≠ u := fun heq => by subst heq; exact hNotReachU hvReach
      simp only [hvu, ↓reduceIte]
      exact hReachLive v hvReach
  · simp only [hfire, Bool.false_eq_true, ↓reduceIte]
    exact hInv

theorem runCascadeSchedule_preserves_invariant {n : Nat}
    (shares : Fin n → List (Fin n)) (roots : List (Fin n)) (live₀ : Fin n → Bool) :
    ∀ (sched : List (Fin n)) (st : CascadeState n),
      CascadeInvariant shares roots live₀ st →
      CascadeInvariant shares roots live₀ (runCascadeSchedule shares st sched)
  | [], _, hInv => hInv
  | u :: us, st, hInv =>
    runCascadeSchedule_preserves_invariant shares roots live₀ us
      (reclaimStep shares st u) (reclaimStep_preserves_invariant shares roots live₀ st u hInv)

def countBoolList {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + countBoolList p xs

def liveNodeCount {n : Nat} (st : CascadeState n) : Nat :=
  countBoolList (fun v => st.live v) (finList n)

theorem countBoolList_le_len {α : Type} (p : α → Bool) : ∀ (xs : List α),
    countBoolList p xs ≤ xs.length
  | [] => Nat.zero_le 0
  | x :: xs => by
    dsimp [countBoolList, List.length]
    have ih := countBoolList_le_len p xs
    cases p x <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

theorem liveNodeCount_le_n {n : Nat} (st : CascadeState n) :
    liveNodeCount st ≤ n := by
  dsimp [liveNodeCount]
  have h := countBoolList_le_len (fun v => st.live v) (finList n)
  rw [finList_length] at h
  exact h

theorem countBoolList_eq_zero_iff {α : Type} (p : α → Bool) :
    ∀ (xs : List α), countBoolList p xs = 0 ↔ ∀ x ∈ xs, p x = false
  | [] => ⟨(fun _ _ h => nomatch h), fun _ => rfl⟩
  | x :: xs => by
    dsimp [countBoolList]
    constructor
    · intro hz y hy
      cases hpx : p x with
      | true => rw [hpx] at hz; simp at hz
      | false =>
        rw [hpx] at hz; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hz
        simp only [List.mem_cons] at hy
        rcases hy with rfl | htail
        · exact hpx
        · exact (countBoolList_eq_zero_iff p xs).mp hz y htail
    · intro hall
      have hx0 : p x = false := hall x (List.Mem.head xs)
      have htail0 : countBoolList p xs = 0 :=
        (countBoolList_eq_zero_iff p xs).mpr (fun y hy => hall y (List.Mem.tail x hy))
      rw [hx0, htail0]; rfl

theorem countBoolList_deactivate_lt {α : Type} [DecidableEq α] (u : α) :
    ∀ (xs : List α) (live : α → Bool),
      DistinctList xs →
      u ∈ xs →
      live u = true →
      countBoolList (fun x => if x = u then false else live x) xs <
        countBoolList live xs
  | [], _, _, hmem, _ => nomatch hmem
  | x :: xs, live, ⟨hxNe, hdXs⟩, hmem, hlu => by
    simp only [List.mem_cons] at hmem
    by_cases hxu : x = u
    · subst hxu
      have hSameTail :
          countBoolList (fun y => if y = x then false else live y) xs = countBoolList live xs := by
        clear hmem
        induction xs with
        | nil => rfl
        | cons y ys ih =>
          have hyx : y ≠ x := fun h => hxNe y (List.Mem.head ys) h.symm
          have ih' := ih (fun z hz => hxNe z (List.Mem.tail y hz)) hdXs.2
          dsimp [countBoolList]
          simp only [hyx, ↓reduceIte]
          omega
      dsimp [countBoolList]
      simp only [↓reduceIte, hlu, Bool.false_eq_true, hSameTail]
      omega
    · rcases hmem with rfl | htail
      · exact False.elim (hxu rfl)
      · have ih := countBoolList_deactivate_lt u xs live hdXs htail hlu
        dsimp [countBoolList]
        simp only [hxu, ↓reduceIte]
        omega

theorem find_none_iff_all_false {α : Type} (p : α → Bool) :
    ∀ (xs : List α), xs.find? p = none → ∀ x ∈ xs, p x = false
  | [], _, _, hmem => nomatch hmem
  | x :: xs, hnone, y, hy => by
    dsimp [List.find?] at hnone
    cases hpx : p x with
    | true => rw [hpx] at hnone; nomatch hnone
    | false =>
      rw [hpx] at hnone
      simp only [List.mem_cons] at hy
      rcases hy with rfl | htail
      · exact hpx
      · exact find_none_iff_all_false p xs hnone y htail

theorem find_some_pred {α : Type} (p : α → Bool) :
    ∀ (xs : List α) {u : α}, xs.find? p = some u → p u = true
  | [], _, h => nomatch h
  | x :: xs, _, h => by
    dsimp [List.find?] at h
    cases hpx : p x with
    | true =>
      rw [hpx] at h
      injection h with hxu; subst hxu
      exact hpx
    | false =>
      rw [hpx] at h
      exact find_some_pred p xs h

theorem releaseCascadeLoop_spec {n : Nat}
    (shares : Fin n → List (Fin n)) (roots : List (Fin n)) (live₀ : Fin n → Bool) :
    ∀ (fuel : Nat) (st : CascadeState n),
      liveNodeCount st ≤ fuel →
      CascadeInvariant shares roots live₀ st →
      CascadeInvariant shares roots live₀ (releaseCascadeLoop shares fuel st) ∧
      CascadeQuiescent (releaseCascadeLoop shares fuel st)
  | 0, st, hcnt, hInv => by
    dsimp [releaseCascadeLoop]
    refine ⟨hInv, ?_⟩
    intro v hvLive
    exfalso
    have hz : countBoolList (fun x => st.live x) (finList n) = 0 := by
      dsimp [liveNodeCount] at hcnt; omega
    have hfalse := (countBoolList_eq_zero_iff (fun x => st.live x) (finList n)).mp hz v (mem_finList v)
    rw [hvLive] at hfalse; nomatch hfalse
  | fuel + 1, st, hcnt, hInv => by
    dsimp [releaseCascadeLoop]
    cases hpick : pickZeroKeeper st with
    | none =>
      refine ⟨hInv, ?_⟩
      intro v hvLive
      have hall := find_none_iff_all_false
        (fun u => st.live u && (st.keepers u == 0)) (finList n) hpick v (mem_finList v)
      rw [hvLive, Bool.true_and] at hall
      cases hk : st.keepers v with
      | zero => rw [hk] at hall; simp at hall
      | succ m => omega
    | some u =>
      have hpred := find_some_pred (fun x => st.live x && (st.keepers x == 0)) (finList n) hpick
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      rcases hpred with ⟨hLiveU, hKeep0⟩
      have hInvNext := reclaimStep_preserves_invariant shares roots live₀ st u hInv
      have hStepFire : (st.live u && (st.keepers u == 0)) = true := by
        simp [hLiveU, hKeep0]
      have hDecCnt : liveNodeCount (reclaimStep shares st u) < liveNodeCount st := by
        dsimp [liveNodeCount, reclaimStep]
        rw [hStepFire]
        exact countBoolList_deactivate_lt u (finList n) st.live
          (distinctList_finList n) (mem_finList u) hLiveU
      exact releaseCascadeLoop_spec shares roots live₀ fuel
        (reclaimStep shares st u) (by omega) hInvNext

def maxRankPlusOne {n : Nat} (rank : Fin n → Nat) : Nat :=
  sumListNat (finList n) (fun u => rank u + 1) + 1

theorem rank_lt_maxRankPlusOne {n : Nat} (rank : Fin n → Nat) (v : Fin n) :
    rank v < maxRankPlusOne rank := by
  dsimp [maxRankPlusOne]
  have hSingle : ∀ xs : List (Fin n), v ∈ xs →
      rank v + 1 ≤ sumListNat xs (fun u => rank u + 1) := by
    intro xs hmem
    induction xs with
    | nil => nomatch hmem
    | cons x tail ih =>
      dsimp [sumListNat]
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | htail
      · omega
      · have iht := ih htail; omega
  have hv := hSingle (finList n) (mem_finList v)
  omega

theorem quiescent_live_implies_reachable {n : Nat}
    (shares : Fin n → List (Fin n)) (roots : List (Fin n)) (rank : Fin n → Nat)
    (hAcyclic : ∀ u w : Fin n, w ∈ shares u → rank w < rank u)
    (st : CascadeState n)
    (hKeepEq : ∀ v : Fin n, st.keepers v = exactKeepers shares roots st.live v)
    (hQuiescent : CascadeQuiescent st) :
    ∀ v : Fin n, st.live v = true → RootReachable shares roots v := by
  let B := maxRankPlusOne rank
  have hClimb : ∀ (fuel : Nat) (v : Fin n),
      B - rank v ≤ fuel → st.live v = true → RootReachable shares roots v := by
    intro fuel
    induction fuel with
    | zero =>
      intro v hle _
      have hlt := rank_lt_maxRankPlusOne rank v
      dsimp [B] at hle
      omega
    | succ fuel ih =>
      intro v hle hvLive
      have hPosKeep : 0 < exactKeepers shares roots st.live v := by
        rw [← hKeepEq v]
        exact hQuiescent v hvLive
      dsimp [exactKeepers] at hPosKeep
      by_cases hRootPos : 0 < countOcc v roots
      · have hvInR := (countOcc_pos_iff_mem v roots).mp hRootPos
        exact ⟨v, hvInR, .refl v⟩
      · have hSumPos : 0 < sumListNat (finList n)
            (fun p => if st.live p then countOcc v (shares p) else 0) := by omega
        rcases (sumListNat_pos_iff (finList n) _).mp hSumPos with ⟨p, _, hpTermPos⟩
        cases hpLive : st.live p with
        | false => rw [hpLive] at hpTermPos; simp at hpTermPos
        | true =>
          rw [hpLive] at hpTermPos
          simp only [↓reduceIte] at hpTermPos
          have hvInP : v ∈ shares p := (countOcc_pos_iff_mem v (shares p)).mp hpTermPos
          have hRankLt : rank v < rank p := hAcyclic p v hvInP
          have hpBound : rank p < B := rank_lt_maxRankPlusOne rank p
          rcases ih p (by omega) hpLive with ⟨r, hrInR, hPathRP⟩
          exact ⟨r, hrInR, sharePath_snoc hPathRP hvInP⟩
  intro v hvLive
  exact hClimb (B - rank v) v (Nat.le_refl _) hvLive

/-- Universal cascade correctness, zero-dangling-reference, and schedule-confluence theorem
    (`∀ n, shares, roots, live₀, rank` on any finite acyclic form DAG with live roots `hRootsLive`
    and initially share-closed live set `hClosed₀`):
    1. Canonical `releaseCascade` terminates in a quiescent state preserving `CascadeInvariant`;
    2. For **any** candidate schedule `sched` reaching quiescence (`stFinal`), a form survives
       (`stFinal.live v = true`) **if and only if** `IsActive ∨ IsLatent`, and is reclaimed
       (`live₀ v = true ∧ stFinal.live v = false`) **if and only if** `IsReclaimable`;
    3. Every surviving form has **all** of its internal shares live (`0` dangling references);
    4. **Full confluence:** any two quiescent runs `sched₁` and `sched₂` (in any zero-keeper
       processing order) produce the **identical** `CascadeState` (`live` and `keepers`). -/
theorem release_cascade_exact_survival_and_confluence {n : Nat}
    (shares : Fin n → List (Fin n)) (roots : List (Fin n))
    (live₀ : Fin n → Bool) (rank : Fin n → Nat)
    (hRootsLive : ∀ r ∈ roots, live₀ r = true)
    (hClosed₀ : ∀ p w : Fin n, live₀ p = true → w ∈ shares p → live₀ w = true)
    (hAcyclic : ∀ u w : Fin n, w ∈ shares u → rank w < rank u) :
    let init := initCascadeState shares roots live₀
    let canon := releaseCascade shares init
    CascadeQuiescent canon ∧
    (∀ v : Fin n, canon.live v = true ↔
      IsActive roots live₀ v ∨ IsLatent shares roots live₀ v) ∧
    (∀ v : Fin n, (live₀ v = true ∧ canon.live v = false) ↔
      IsReclaimable shares roots live₀ v) ∧
    (∀ p w : Fin n, canon.live p = true → w ∈ shares p → canon.live w = true) ∧
    (∀ sched₁ sched₂ : List (Fin n),
      let s₁ := runCascadeSchedule shares init sched₁
      let s₂ := runCascadeSchedule shares init sched₂
      CascadeQuiescent s₁ → CascadeQuiescent s₂ →
      s₁ = s₂ ∧
      (∀ v : Fin n, s₁.live v = true ↔
        IsActive roots live₀ v ∨ IsLatent shares roots live₀ v)) := by
  let init := initCascadeState shares roots live₀
  have hReachLive₀ : ∀ v : Fin n, RootReachable shares roots v → live₀ v = true := by
    rintro v ⟨r, hrMem, hPath⟩
    have hWalk : ∀ {a b : Fin n}, SharePath shares a b → live₀ a = true → live₀ b = true := by
      intro a b hp
      induction hp with
      | refl _ => exact id
      | edge hxw _ ih => intro ha; exact ih (hClosed₀ _ _ ha hxw)
    exact hWalk hPath (hRootsLive r hrMem)
  have hInitInv : CascadeInvariant shares roots live₀ init :=
    ⟨fun _ => rfl, fun _ h => h, hClosed₀, hReachLive₀⟩
  have hChar : ∀ st : CascadeState n,
      CascadeInvariant shares roots live₀ st →
      CascadeQuiescent st →
      ∀ v : Fin n, st.live v = true ↔
        (IsActive roots live₀ v ∨ IsLatent shares roots live₀ v) := by
    intro st ⟨hKeep, hSub, _, hReachKeep⟩ hQuiesc v
    constructor
    · intro hvLive
      have hReach := quiescent_live_implies_reachable shares roots rank hAcyclic st hKeep hQuiesc v hvLive
      have hv0 := hSub v hvLive
      by_cases hInR : v ∈ roots
      · exact Or.inl ⟨hv0, hInR⟩
      · exact Or.inr ⟨hv0, hInR, hReach⟩
    · rintro (⟨_, hInR⟩ | ⟨_, _, hReach⟩)
      · exact hReachKeep v ⟨v, hInR, .refl v⟩
      · exact hReachKeep v hReach
  rcases releaseCascadeLoop_spec shares roots live₀ n init (liveNodeCount_le_n init) hInitInv
    with ⟨hCanonInv, hCanonQuiesc⟩
  have hCanonLive := hChar (releaseCascade shares init) hCanonInv hCanonQuiesc
  refine ⟨hCanonQuiesc, hCanonLive, ?_, hCanonInv.2.2.1, ?_⟩
  · intro v
    have hPart := (three_memory_modes_partition shares roots live₀ v).1
    have hDisj1 := (three_memory_modes_partition shares roots live₀ v).2.2.1
    have hDisj2 := (three_memory_modes_partition shares roots live₀ v).2.2.2
    constructor
    · rintro ⟨hv0, hvDead⟩
      rcases hPart.mp hv0 with hAct | hLat | hRec
      · have hSurv := (hCanonLive v).mpr (Or.inl hAct)
        rw [hvDead] at hSurv; nomatch hSurv
      · have hSurv := (hCanonLive v).mpr (Or.inr hLat)
        rw [hvDead] at hSurv; nomatch hSurv
      · exact hRec
    · intro hRec
      refine ⟨hRec.1, ?_⟩
      cases hc : (releaseCascade shares init).live v with
      | false => rfl
      | true =>
        exfalso
        rcases (hCanonLive v).mp hc with hAct | hLat
        · exact hDisj1 ⟨hAct, hRec⟩
        · exact hDisj2 ⟨hLat, hRec⟩
  · intro sched₁ sched₂
    dsimp only
    intro hQ₁ hQ₂
    have hInv₁ := runCascadeSchedule_preserves_invariant shares roots live₀ sched₁ init hInitInv
    have hInv₂ := runCascadeSchedule_preserves_invariant shares roots live₀ sched₂ init hInitInv
    have hLive₁ := hChar _ hInv₁ hQ₁
    have hLive₂ := hChar _ hInv₂ hQ₂
    have hEqLive : (runCascadeSchedule shares init sched₁).live =
        (runCascadeSchedule shares init sched₂).live := by
      funext v
      have hIff : (runCascadeSchedule shares init sched₁).live v = true ↔
          (runCascadeSchedule shares init sched₂).live v = true :=
        Iff.trans (hLive₁ v) (hLive₂ v).symm
      cases h1 : (runCascadeSchedule shares init sched₁).live v <;>
        cases h2 : (runCascadeSchedule shares init sched₂).live v
      · rfl
      · exfalso; have := hIff.mpr h2; rw [h1] at this; nomatch this
      · exfalso; have := hIff.mp h1; rw [h2] at this; nomatch this
      · rfl
    have hEqKeep : (runCascadeSchedule shares init sched₁).keepers =
        (runCascadeSchedule shares init sched₂).keepers := by
      funext v
      rw [hInv₁.1 v, hInv₂.1 v, hEqLive]
    cases hs1 : runCascadeSchedule shares init sched₁ with
    | mk l1 k1 =>
      cases hs2 : runCascadeSchedule shares init sched₂ with
      | mk l2 k2 =>
        rw [hs1, hs2] at hEqLive hEqKeep
        dsimp at hEqLive hEqKeep
        subst hEqLive; subst hEqKeep
        refine ⟨rfl, ?_⟩
        rw [← hs1]
        exact hLive₁

-- ============================================================================
-- 3. Schedule-Free Causal Diamond and Speed Limit / Proper-Time Budget
-- ============================================================================

/-- Scoped local transition over node states `State = Loc → Val` with proved `write_frame`
    (outside `footprint`) and `read_local` (output inside `footprint` depends only on `s` on `footprint`). -/
structure LocalEvent (Loc Val : Type) where
  footprint   : List Loc
  step        : (Loc → Val) → (Loc → Val)
  write_frame : ∀ (s : Loc → Val) (l : Loc), l ∉ footprint → step s l = s l
  read_local  : ∀ (s₁ s₂ : Loc → Val),
    (∀ x ∈ footprint, s₁ x = s₂ x) →
    ∀ l ∈ footprint, step s₁ l = step s₂ l

/-- Disjointness of two event footprints (`footprint e₁ ∩ footprint e₂ = ∅`). -/
def FootprintDisjoint {Loc Val : Type} (e₁ e₂ : LocalEvent Loc Val) : Prop :=
  ∀ x ∈ e₁.footprint, x ∉ e₂.footprint

theorem footprintDisjoint_symm {Loc Val : Type} {e₁ e₂ : LocalEvent Loc Val}
    (h : FootprintDisjoint e₁ e₂) : FootprintDisjoint e₂ e₁ :=
  fun y hy hx => h y hx hy

/-- Universal causal diamond commutativity (`∀ Loc, Val, e₁, e₂, s`):
    any two local events with proved `write_frame`, `read_local`, and disjoint footprints commute. -/
theorem causal_diamond_commutes {Loc Val : Type}
    (e₁ e₂ : LocalEvent Loc Val) (s : Loc → Val)
    (hDisj : FootprintDisjoint e₁ e₂) :
    e₂.step (e₁.step s) = e₁.step (e₂.step s) := by
  funext l
  cases Classical.em (l ∈ e₁.footprint) with
  | inl hl1 =>
    have hlNot2 : l ∉ e₂.footprint := hDisj l hl1
    rw [e₂.write_frame (e₁.step s) l hlNot2]
    have hAgreeOn1 : ∀ x ∈ e₁.footprint, e₂.step s x = s x :=
      fun x hx => e₂.write_frame s x (hDisj x hx)
    rw [e₁.read_local (e₂.step s) s hAgreeOn1 l hl1]
  | inr hlNot1 =>
    cases Classical.em (l ∈ e₂.footprint) with
    | inl hl2 =>
      rw [e₁.write_frame (e₂.step s) l hlNot1]
      have hAgreeOn2 : ∀ y ∈ e₂.footprint, e₁.step s y = s y :=
        fun y hy => e₁.write_frame s y (footprintDisjoint_symm hDisj y hy)
      rw [e₂.read_local (e₁.step s) s hAgreeOn2 l hl2]
    | inr hlNot2 =>
      rw [e₂.write_frame (e₁.step s) l hlNot2,
          e₁.write_frame s l hlNot1,
          e₁.write_frame (e₂.step s) l hlNot1,
          e₂.write_frame s l hlNot2]

/-- Sequential execution of a batch of local events in a chosen schedule order. -/
def runEventBatch {Loc Val : Type} (s : Loc → Val) : List (LocalEvent Loc Val) → (Loc → Val)
  | [] => s
  | e :: es => runEventBatch (e.step s) es

/-- Pairwise footprint disjointness of an event batch. -/
def PairwiseDisjointBatch {Loc Val : Type} : List (LocalEvent Loc Val) → Prop
  | [] => True
  | e :: es => (∀ e' ∈ es, FootprintDisjoint e e') ∧ PairwiseDisjointBatch es

/-- Arbitrary list permutation generated by adjacent swaps (`List.Perm`). -/
inductive EventPerm {α : Type} : List α → List α → Prop where
  | nil : EventPerm [] []
  | cons (x : α) {l₁ l₂ : List α} : EventPerm l₁ l₂ → EventPerm (x :: l₁) (x :: l₂)
  | swap (x y : α) (l : List α) : EventPerm (y :: x :: l) (x :: y :: l)
  | trans {l₁ l₂ l₃ : List α} : EventPerm l₁ l₂ → EventPerm l₂ l₃ → EventPerm l₁ l₃

theorem eventPerm_mem_iff {α : Type} :
    ∀ {l₁ l₂ : List α}, EventPerm l₁ l₂ → ∀ z : α, z ∈ l₁ ↔ z ∈ l₂
  | _, _, .nil, _ => Iff.rfl
  | _, _, .cons x h, z => by
    simp only [List.mem_cons]
    exact or_congr Iff.rfl (eventPerm_mem_iff h z)
  | _, _, .swap x y l, z => by
    simp only [List.mem_cons]
    constructor
    · rintro (rfl | rfl | hz)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hz)
    · rintro (rfl | rfl | hz)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hz)
  | _, _, .trans h₁ h₂, z => Iff.trans (eventPerm_mem_iff h₁ z) (eventPerm_mem_iff h₂ z)

theorem eventPerm_preserves_disjoint {Loc Val : Type} :
    ∀ {b₁ b₂ : List (LocalEvent Loc Val)},
      EventPerm b₁ b₂ → PairwiseDisjointBatch b₁ → PairwiseDisjointBatch b₂
  | _, _, .nil, h => h
  | _, _, .cons e h, ⟨hHead, hTail⟩ =>
    ⟨fun e' he' => hHead e' ((eventPerm_mem_iff h e').mpr he'),
     eventPerm_preserves_disjoint h hTail⟩
  | _, _, .swap x y l, ⟨hyHead, ⟨hxHead, hlDisj⟩⟩ => by
    refine ⟨?_, ?_, hlDisj⟩
    · intro e' he'
      simp only [List.mem_cons] at he'
      rcases he' with rfl | hmem
      · exact footprintDisjoint_symm (hyHead x (List.Mem.head l))
      · exact hxHead e' hmem
    · intro e' he'
      exact hyHead e' (List.Mem.tail x he')
  | _, _, .trans h₁ h₂, h =>
    eventPerm_preserves_disjoint h₂ (eventPerm_preserves_disjoint h₁ h)

/-- Schedule invariance for **any two permutations** of a pairwise footprint-disjoint event batch. -/
theorem pairwise_disjoint_batch_perm_invariant {Loc Val : Type} :
    ∀ {b₁ b₂ : List (LocalEvent Loc Val)},
      EventPerm b₁ b₂ →
      PairwiseDisjointBatch b₁ →
      ∀ s : Loc → Val, runEventBatch s b₁ = runEventBatch s b₂
  | _, _, .nil, _, _ => rfl
  | _, _, .cons e h, ⟨_, hTail⟩, s =>
    pairwise_disjoint_batch_perm_invariant h hTail (e.step s)
  | _, _, .swap x y l, ⟨hyHead, _⟩, s => by
    dsimp [runEventBatch]
    rw [causal_diamond_commutes y x s (hyHead x (List.Mem.head l))]
  | _, _, .trans h₁ h₂, hDisj, s =>
    Eq.trans
      (pairwise_disjoint_batch_perm_invariant h₁ hDisj s)
      (pairwise_disjoint_batch_perm_invariant h₂ (eventPerm_preserves_disjoint h₁ hDisj) s)

/-- Concrete two-node periodic network transfer step over node states `(phase, batonLoad) : Nat × Nat`:
    reads only `src` and `dst`; if `src` has a baton (`0 < batonLoad`) and completes `period`
    (`phase + 1 ≥ period`), `src` resets phase to `0` and transfers `1` baton to `dst`
    (otherwise `src` advances its local phase `(phase + 1) % period`). -/
def twoNodeRelayStepFn {Loc : Type} [DecidableEq Loc] (src dst : Loc) (period : Nat)
    (s : Loc → Nat × Nat) (l : Loc) : Nat × Nat :=
  let (phS, batS) := s src
  let (phD, batD) := s dst
  if src = dst then
    if l = src then
      if 0 < batS && decide (period ≤ phS + 1) then (0, batS)
      else ((phS + 1) % period, batS)
    else s l
  else
    if l = src then
      if 0 < batS && decide (period ≤ phS + 1) then (0, batS - 1)
      else ((phS + 1) % period, batS)
    else if l = dst then
      if 0 < batS && decide (period ≤ phS + 1) then (phD, batD + 1)
      else (phD, batD)
    else s l

/-- Concrete `LocalEvent` instance for a two-node periodic transfer with proved `write_frame`
    and `read_local` on `footprint = [src, dst]`. -/
def twoNodeRelayEvent {Loc : Type} [DecidableEq Loc] (src dst : Loc) (period : Nat) :
    LocalEvent Loc (Nat × Nat) where
  footprint := [src, dst]
  step := twoNodeRelayStepFn src dst period
  write_frame := by
    intro s l hlNot
    have hneSrc : l ≠ src := fun h => hlNot (by simp [h])
    have hneDst : l ≠ dst := fun h => hlNot (by simp [h])
    dsimp [twoNodeRelayStepFn]
    by_cases hsd : src = dst
    · subst hsd; simp [hneSrc]
    · simp [hsd, hneSrc, hneDst]
  read_local := by
    intro s₁ s₂ hAgree l hlMem
    have hSrc : s₁ src = s₂ src := hAgree src (List.Mem.head [dst])
    have hDst : s₁ dst = s₂ dst := hAgree dst (List.Mem.tail src (List.Mem.head []))
    have hLoc : s₁ l = s₂ l := hAgree l hlMem
    dsimp [twoNodeRelayStepFn]
    rw [hSrc, hDst, hLoc]

/-- Any two concrete periodic handoff steps on disjoint node pairs `{u₁, v₁} ∩ {u₂, v₂} = ∅`
    commute identically on **every** network state `s` (and preserve total baton sum across
    distinct `src ≠ dst`). -/
theorem two_node_relay_events_commute {Loc : Type} [DecidableEq Loc]
    (u₁ v₁ u₂ v₂ : Loc) (p₁ p₂ : Nat)
    (h12 : u₁ ≠ u₂) (h12' : u₁ ≠ v₂) (h21 : v₁ ≠ u₂) (h22 : v₁ ≠ v₂)
    (s : Loc → Nat × Nat) :
    let e₁ := twoNodeRelayEvent u₁ v₁ p₁
    let e₂ := twoNodeRelayEvent u₂ v₂ p₂
    e₂.step (e₁.step s) = e₁.step (e₂.step s) ∧
    (u₁ ≠ v₁ → (e₁.step s u₁).2 + (e₁.step s v₁).2 = (s u₁).2 + (s v₁).2) := by
  dsimp only
  have hDisj : FootprintDisjoint (twoNodeRelayEvent u₁ v₁ p₁) (twoNodeRelayEvent u₂ v₂ p₂) := by
    intro x hx hy
    simp only [twoNodeRelayEvent, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with h | h
    · exact h12 h
    · exact h12' h
    · exact h21 h
    · exact h22 h
  refine ⟨causal_diamond_commutes _ _ s hDisj, ?_⟩
  intro huv
  have hvu : v₁ ≠ u₁ := Ne.symm huv
  dsimp [twoNodeRelayEvent, twoNodeRelayStepFn]
  simp only [huv, hvu, ↓reduceIte]
  by_cases hbat : 0 < (s u₁).2
  · by_cases hper : p₁ ≤ (s u₁).1 + 1
    · simp [hbat, hper]; omega
    · simp [hbat, hper]
  · simp [hbat]

/-- Elementary causal tick on an integer / metric chain:
    either an `externalStep dx` bounded to at most `1` neighbor link (`|dx| ≤ 1`)
    or an `internalStep` advancing an internal share of a composite form (`dx = 0`). -/
inductive ElementaryTick where
  | externalStep (dx : Int) (hBound : dx.natAbs ≤ 1) : ElementaryTick
  | internalStep : ElementaryTick

def tickDisplacement : ElementaryTick → Int
  | .externalStep dx _ => dx
  | .internalStep => 0

def isInternalTick : ElementaryTick → Bool
  | .externalStep _ _ => false
  | .internalStep => true

def IsForwardRelay : ElementaryTick → Prop
  | .externalStep 1 _ => True
  | _ => False

def IsBackwardRelay : ElementaryTick → Prop
  | .externalStep (-1) _ => True
  | _ => False

def trajectoryEnd (x₀ : Int) : List ElementaryTick → Int
  | [] => x₀
  | t :: ts => trajectoryEnd (x₀ + tickDisplacement t) ts

def trajectoryNetDisp : List ElementaryTick → Int
  | [] => 0
  | t :: ts => tickDisplacement t + trajectoryNetDisp ts

def internalTickCount : List ElementaryTick → Nat
  | [] => 0
  | t :: ts => (if isInternalTick t then 1 else 0) + internalTickCount ts

theorem trajectoryEnd_eq_add_netDisp :
    ∀ (ts : List ElementaryTick) (x₀ : Int),
      trajectoryEnd x₀ ts = x₀ + trajectoryNetDisp ts
  | [], x₀ => by simp [trajectoryEnd, trajectoryNetDisp]
  | t :: ts, x₀ => by
    dsimp [trajectoryEnd, trajectoryNetDisp]
    rw [trajectoryEnd_eq_add_netDisp ts (x₀ + tickDisplacement t)]
    omega

theorem tickDisplacement_bounds (t : ElementaryTick) :
    -1 ≤ tickDisplacement t ∧ tickDisplacement t ≤ 1 ∧
    (tickDisplacement t = 1 ↔ IsForwardRelay t) ∧
    (tickDisplacement t = -1 ↔ IsBackwardRelay t) := by
  cases t with
  | internalStep =>
    dsimp [tickDisplacement, IsForwardRelay, IsBackwardRelay]
    exact ⟨by omega, by omega, ⟨fun h => by omega, False.elim⟩, ⟨fun h => by omega, False.elim⟩⟩
  | externalStep dx hBound =>
    have hdx : dx = -1 ∨ dx = 0 ∨ dx = 1 := by omega
    rcases hdx with rfl | rfl | rfl <;>
      dsimp [tickDisplacement, IsForwardRelay, IsBackwardRelay] <;>
      exact ⟨by omega, by omega,
             ⟨fun h => by first | trivial | omega, fun h => by first | rfl | nomatch h⟩,
             ⟨fun h => by first | trivial | omega, fun h => by first | rfl | nomatch h⟩⟩

theorem internalTickCount_eq_zero_of_all {P : ElementaryTick → Prop}
    (hImp : ∀ u : ElementaryTick, P u → isInternalTick u = false) :
    ∀ (xs : List ElementaryTick), (∀ u ∈ xs, P u) → internalTickCount xs = 0
  | [], _ => rfl
  | u :: us, hAll => by
    have hu := hImp u (hAll u (List.Mem.head us))
    have hus := internalTickCount_eq_zero_of_all hImp us (fun w hw => hAll w (List.Mem.tail u hw))
    simp [internalTickCount, hu, hus]

theorem trajectoryNetDisp_bounds_and_extremes :
    ∀ (ts : List ElementaryTick),
      -(ts.length : Int) ≤ trajectoryNetDisp ts ∧
      trajectoryNetDisp ts ≤ (ts.length : Int) ∧
      (trajectoryNetDisp ts = (ts.length : Int) ↔
        (∀ t ∈ ts, IsForwardRelay t) ∧ internalTickCount ts = 0) ∧
      (trajectoryNetDisp ts = -(ts.length : Int) ↔
        (∀ t ∈ ts, IsBackwardRelay t) ∧ internalTickCount ts = 0)
  | [] => by
    simp [trajectoryNetDisp, internalTickCount]
  | t :: ts => by
    rcases trajectoryNetDisp_bounds_and_extremes ts with ⟨hLo, hHi, hPosIff, hNegIff⟩
    rcases tickDisplacement_bounds t with ⟨htLo, htHi, htPos, htNeg⟩
    dsimp [trajectoryNetDisp, List.length]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · constructor
      · intro hEq
        have hd1 : tickDisplacement t = 1 := by omega
        have hsEq : trajectoryNetDisp ts = (ts.length : Int) := by omega
        have htFwd : IsForwardRelay t := htPos.mp hd1
        rcases hPosIff.mp hsEq with ⟨hAllTs, hInt0⟩
        have htNotInt : isInternalTick t = false := by
          cases t with
          | internalStep => nomatch htFwd
          | externalStep _ _ => rfl
        refine ⟨?_, ?_⟩
        · intro u hu
          simp only [List.mem_cons] at hu
          rcases hu with rfl | htail
          · exact htFwd
          · exact hAllTs u htail
        · simp [internalTickCount, htNotInt, hInt0]
      · rintro ⟨hAll, _⟩
        have hd1 : tickDisplacement t = 1 := htPos.mpr (hAll t (List.Mem.head ts))
        have hTailFwd : ∀ u ∈ ts, IsForwardRelay u := fun u hu => hAll u (List.Mem.tail t hu)
        have hTailInt0 : internalTickCount ts = 0 :=
          internalTickCount_eq_zero_of_all
            (fun u huF => by cases u with | internalStep => nomatch huF | externalStep _ _ => rfl)
            ts hTailFwd
        have hsEq := hPosIff.mpr ⟨hTailFwd, hTailInt0⟩
        omega
    · constructor
      · intro hEq
        have hdNeg1 : tickDisplacement t = -1 := by omega
        have hsEq : trajectoryNetDisp ts = -(ts.length : Int) := by omega
        have htBwd : IsBackwardRelay t := htNeg.mp hdNeg1
        rcases hNegIff.mp hsEq with ⟨hAllTs, hInt0⟩
        have htNotInt : isInternalTick t = false := by
          cases t with
          | internalStep => nomatch htBwd
          | externalStep _ _ => rfl
        refine ⟨?_, ?_⟩
        · intro u hu
          simp only [List.mem_cons] at hu
          rcases hu with rfl | htail
          · exact htBwd
          · exact hAllTs u htail
        · simp [internalTickCount, htNotInt, hInt0]
      · rintro ⟨hAll, _⟩
        have hdNeg1 : tickDisplacement t = -1 := htNeg.mpr (hAll t (List.Mem.head ts))
        have hTailBwd : ∀ u ∈ ts, IsBackwardRelay u := fun u hu => hAll u (List.Mem.tail t hu)
        have hTailInt0 : internalTickCount ts = 0 :=
          internalTickCount_eq_zero_of_all
            (fun u huB => by cases u with | internalStep => nomatch huB | externalStep _ _ => rfl)
            ts hTailBwd
        have hsEq := hNegIff.mpr ⟨hTailBwd, hTailInt0⟩
        omega

/-- Linear displacement bound for step sequences with internal pauses (`∀ x₀, ticks`):
    1. `|x(T) - x(0)| ≤ T` (`T = ticks.length`);
    2. `|x(T) - x(0)| = T` **if and only if** `internalTickCount ticks = 0` and all `T` steps are
       codirectional `±1` external steps (either all `+1` or all `-1`). -/
theorem paused_step_displacement_bound_and_extremes (x₀ : Int) (ticks : List ElementaryTick) :
    let T := ticks.length
    (trajectoryEnd x₀ ticks - x₀).natAbs ≤ T ∧
    ((trajectoryEnd x₀ ticks - x₀).natAbs = T ↔
      internalTickCount ticks = 0 ∧
      ((∀ t ∈ ticks, IsForwardRelay t) ∨ (∀ t ∈ ticks, IsBackwardRelay t))) := by
  dsimp only
  have hDiff : trajectoryEnd x₀ ticks - x₀ = trajectoryNetDisp ticks := by
    rw [trajectoryEnd_eq_add_netDisp]; omega
  rw [hDiff]
  rcases trajectoryNetDisp_bounds_and_extremes ticks with ⟨hLo, hHi, hPosIff, hNegIff⟩
  refine ⟨by omega, ?_⟩
  constructor
  · intro hAbsEq
    have hCases : trajectoryNetDisp ticks = (ticks.length : Int) ∨
                  trajectoryNetDisp ticks = -(ticks.length : Int) := by omega
    rcases hCases with hP | hN
    · rcases hPosIff.mp hP with ⟨hAllF, hInt0⟩
      exact ⟨hInt0, Or.inl hAllF⟩
    · rcases hNegIff.mp hN with ⟨hAllB, hInt0⟩
      exact ⟨hInt0, Or.inr hAllB⟩
  · rintro ⟨hInt0, hAllF | hAllB⟩
    · have hP := hPosIff.mpr ⟨hAllF, hInt0⟩; omega
    · have hN := hNegIff.mpr ⟨hAllB, hInt0⟩; omega

theorem nat_div_le_of_le (a b k : Nat) (hab : a ≤ b) : a / k ≤ b / k := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · by_cases hlt : b / k < a / k
    · exfalso
      have h1 : b / k + 1 ≤ a / k := by omega
      have h2 : k * (b / k + 1) ≤ k * (a / k) := Nat.mul_le_mul_left k h1
      have h3 : k * (b / k + 1) = k * (b / k) + k := by grind
      have ha := Nat.div_add_mod a k
      have hb := Nat.div_add_mod b k
      have hrem : b % k < k := Nat.mod_lt b (by omega)
      omega
    · omega

/-- Linear step budget and monotone non-increase of completed internal revolutions (`∀ T, k ≥ 1`):
    1. Spending `m` external steps and `k ≥ 1` internal steps satisfies `m < m + k`, and Euclidean
       budget conservation `m + k * ((T - m) / k) + (T - m) % k = T` for `m ≤ T`;
    2. Completed internal turns `(T - m) / k` are monotonically non-increasing (`m₁ ≤ m₂ →
       (T - m₂) / k ≤ (T - m₁) / k`), strictly decrease whenever `m` increases by `k`
       (`m₁ + k ≤ m₂ ≤ T`), reach `0` at `m = T`, and exhibit an explicit non-strict step for
       every `k ≥ 2` (`((2 * k - 1) - 0) / k = 1 = ((2 * k - 1) - 1) / k`). -/
theorem completed_internal_turns_antitone
    (T k m m₁ m₂ : Nat) (hkPos : 1 ≤ k) :
    (m < m + k) ∧
    (m ≤ T → m + k * ((T - m) / k) + (T - m) % k = T) ∧
    (m₁ ≤ m₂ → (T - m₂) / k ≤ (T - m₁) / k) ∧
    (m₁ + k ≤ m₂ → m₂ ≤ T → (T - m₂) / k < (T - m₁) / k) ∧
    ((T - T) / k = 0) ∧
    (2 ≤ k → ((2 * k - 1 - 0) / k = 1 ∧ (2 * k - 1 - 1) / k = 1)) := by
  refine ⟨by omega, ?_, ?_, ?_, by simp, ?_⟩
  · intro hmLe
    have hdiv := Nat.div_add_mod (T - m) k
    omega
  · intro hm12
    exact nat_div_le_of_le (T - m₂) (T - m₁) k (by omega)
  · intro hmStep hm2T
    have hAdd : (T - m₂ + k) ≤ T - m₁ := by omega
    have hMono := nat_div_le_of_le (T - m₂ + k) (T - m₁) k hAdd
    have hShift : (T - m₂ + k) / k = (T - m₂) / k + 1 :=
      Nat.add_div_right (T - m₂) hkPos
    omega
  · intro hk2
    have h0 : 2 * k - 1 - 0 = (k - 1) + k := by omega
    have h1 : 2 * k - 1 - 1 = (k - 2) + k := by omega
    rw [h0, h1, Nat.add_div_right (k - 1) hkPos, Nat.add_div_right (k - 2) hkPos,
        Nat.div_eq_of_lt (by omega : k - 1 < k), Nat.div_eq_of_lt (by omega : k - 2 < k)]
    exact ⟨rfl, rfl⟩

/- Exact Arithmetic and Rational Geometry of Counter-Continuations `(p + q, p - q, 4pq)` (`0% float`). -/

/-- Exact rational number `(num : Int) / (den : Nat)` with positive denominator `0 < den`. -/
structure RatPair where
  num     : Int
  den     : Nat
  den_pos : 0 < den
  deriving DecidableEq, Repr

/-- Exact cross-multiplied equality of rational pairs (`0% float`). -/
def ratEq (x y : RatPair) : Prop :=
  x.num * (y.den : Int) = y.num * (x.den : Int)

def ratOfInt (z : Int) : RatPair := ⟨z, 1, by decide⟩

def ratAdd (x y : RatPair) : RatPair :=
  ⟨x.num * (y.den : Int) + y.num * (x.den : Int), x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def ratSub (x y : RatPair) : RatPair :=
  ⟨x.num * (y.den : Int) - y.num * (x.den : Int), x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def ratMul (x y : RatPair) : RatPair :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def counterTInt (p q : Int) : Int := p + q
def counterXInt (p q : Int) : Int := p - q
def counterInvInt (p q : Int) : Int := 4 * p * q

abbrev CounterRatState := RatPair × RatPair

def counterTRat (s : CounterRatState) : RatPair := ratAdd s.1 s.2
def counterXRat (s : CounterRatState) : RatPair := ratSub s.1 s.2
def counterInvRat (s : CounterRatState) : RatPair :=
  ratMul (ratOfInt 4) (ratMul s.1 s.2)

/-- Reciprocal rational scaling `(p, q) ↦ (p * (a/b), q * (b/a))` for `a, b > 0`. -/
def scaleCounter (a b : Nat) (ha : 0 < a) (hb : 0 < b) (s : CounterRatState) : CounterRatState :=
  (ratMul s.1 ⟨(a : Int), b, hb⟩, ratMul s.2 ⟨(b : Int), a, ha⟩)

/-- Fundamental identity `T^2 - X^2 = 4pq`, invariance of `4pq`, and exact group composition /
    inversion of `scaleCounter` (`∀ p, q : Int`, `∀ s : CounterRatState`, `∀ a, b, a₁, b₁, a₂, b₂ > 0`). -/
theorem counter_continuation_identity_and_scaling
    (p q : Int) (s : CounterRatState)
    (a b a₁ b₁ a₂ b₂ : Nat)
    (ha : 0 < a) (hb : 0 < b)
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) :
    let T := counterTRat s
    let X := counterXRat s
    let s' := scaleCounter a b ha hb s
    let T' := counterTRat s'
    let X' := counterXRat s'
    let s₁₂ := scaleCounter a₂ b₂ ha₂ hb₂ (scaleCounter a₁ b₁ ha₁ hb₁ s)
    let sProd := scaleCounter (a₁ * a₂) (b₁ * b₂) (Nat.mul_pos ha₁ ha₂) (Nat.mul_pos hb₁ hb₂) s
    let sInv := scaleCounter b a hb ha s'
    (counterTInt p q * counterTInt p q - counterXInt p q * counterXInt p q = counterInvInt p q) ∧
    ratEq (ratSub (ratMul T T) (ratMul X X)) (counterInvRat s) ∧
    ratEq (counterInvRat s') (counterInvRat s) ∧
    ratEq (ratSub (ratMul T' T') (ratMul X' X')) (ratSub (ratMul T T) (ratMul X X)) ∧
    (ratEq s₁₂.1 sProd.1 ∧ ratEq s₁₂.2 sProd.2) ∧
    (ratEq sInv.1 s.1 ∧ ratEq sInv.2 s.2) := by
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · dsimp [counterTInt, counterXInt, counterInvInt]; grind
  · dsimp [ratEq, counterTRat, counterXRat, counterInvRat, ratAdd, ratSub, ratMul, ratOfInt]; grind
  · dsimp [ratEq, scaleCounter, counterInvRat, ratMul, ratOfInt]; grind
  · dsimp [ratEq, scaleCounter, counterTRat, counterXRat, ratAdd, ratSub, ratMul]; grind
  · dsimp [ratEq, scaleCounter, ratMul]; grind
  · dsimp [ratEq, scaleCounter, ratMul]; grind
  · dsimp [ratEq, scaleCounter, ratMul]; grind
  · dsimp [ratEq, scaleCounter, ratMul]; grind

def pythagoreanVel (a b : Nat) (ha : 0 < a) (_hb : 0 < b) : RatPair :=
  ⟨(a : Int) * (a : Int) - (b : Int) * (b : Int), a * a + b * b,
   Nat.add_pos_left (Nat.mul_pos ha ha) (b * b)⟩

def pythagoreanTau (a b : Nat) (ha : 0 < a) (_hb : 0 < b) : RatPair :=
  ⟨2 * (a : Int) * (b : Int), a * a + b * b,
   Nat.add_pos_left (Nat.mul_pos ha ha) (b * b)⟩

/-- Root-free Pythagorean rational ratios on quadratically parameterized states `p = a^2, q = b^2`
    (in exact order `p = a^2, q = b^2` so `X = p - q = a^2 - b^2` carries the sign of `v`):
    linear proper step `τ_step = 2 * a * b`, `v = (a^2 - b^2)/(a^2 + b^2)`,
    `τ = (2 * a * b)/(a^2 + b^2)` satisfy `v^2 + τ^2 = 1` (including `a = 3, b = 1 → p = 9, q = 1,
    v = 4/5, τ = 3/5`), and composition `(a₁ * a₂, b₁ * b₂)` matches `(v₁ + v₂) / (1 + v₁ * v₂)`
    in exact cross-multiplied integer form. -/
theorem pythagorean_rational_velocity_and_addition
    (a b a₁ b₁ a₂ b₂ : Nat)
    (ha : 0 < a) (hb : 0 < b)
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) :
    let pSq : Int := (a : Int) * (a : Int)
    let qSq : Int := (b : Int) * (b : Int)
    let tauStep : Int := 2 * (a : Int) * (b : Int)
    let v := pythagoreanVel a b ha hb
    let τ := pythagoreanTau a b ha hb
    let sScaled := scaleCounter a b ha hb (ratOfInt 1, ratOfInt 1)
    let v₁ := pythagoreanVel a₁ b₁ ha₁ hb₁
    let v₂ := pythagoreanVel a₂ b₂ ha₂ hb₂
    let v₁₂ := pythagoreanVel (a₁ * a₂) (b₁ * b₂) (Nat.mul_pos ha₁ ha₂) (Nat.mul_pos hb₁ hb₂)
    let vSum := ratAdd v₁ v₂
    let denom := ratAdd (ratOfInt 1) (ratMul v₁ v₂)
    -- 1. Quadratic state `(p = a^2, q = b^2)` has `X = a^2 - b^2` and `4 p q = (2 a b)^2`:
    (counterXInt pSq qSq = (a : Int) * (a : Int) - (b : Int) * (b : Int) ∧
     counterInvInt pSq qSq = tauStep * tauStep) ∧
    -- 2. `X(scaleCounter a b (1,1)) / T(scaleCounter a b (1,1)) = v` and `v^2 + τ^2 = 1`:
    ratEq (ratMul v (counterTRat sScaled)) (counterXRat sScaled) ∧
    ratEq (ratAdd (ratMul v v) (ratMul τ τ)) (ratOfInt 1) ∧
    -- 3. Explicit `(a, b) = (3, 1)` check (`p = 9, q = 1`, `v = 4/5`, `τ = 3/5`):
    ((3 * 3, 1 * 1) = (9, 1) ∧
     ratEq (pythagoreanVel 3 1 (by decide) (by decide)) ⟨4, 5, by decide⟩ ∧
     ratEq (pythagoreanTau 3 1 (by decide) (by decide)) ⟨3, 5, by decide⟩) ∧
    -- 4. Exact rational velocity-addition law `v₁₂ * (1 + v₁ v₂) = v₁ + v₂`:
    (0 < denom.num ∧ ratEq (ratMul v₁₂ denom) vSum) := by
  refine ⟨⟨rfl, by dsimp [counterInvInt]; grind⟩, ?_, ?_, ⟨rfl, rfl, rfl⟩, ⟨?_, ?_⟩⟩
  · dsimp [ratEq, pythagoreanVel, scaleCounter, counterTRat, counterXRat,
           ratAdd, ratSub, ratMul, ratOfInt]; grind
  · dsimp [ratEq, pythagoreanVel, pythagoreanTau, ratAdd, ratMul, ratOfInt]; grind
  · dsimp [pythagoreanVel, ratAdd, ratMul, ratOfInt]
    have hident :
        (1 * (((a₁ : Int) * a₁ + (b₁ : Int) * b₁) * ((a₂ : Int) * a₂ + (b₂ : Int) * b₂)) +
          (((a₁ : Int) * a₁ - (b₁ : Int) * b₁) * ((a₂ : Int) * a₂ - (b₂ : Int) * b₂)) * 1) =
        2 * ((a₁ : Int) * a₁ * ((a₂ : Int) * a₂) + (b₁ : Int) * b₁ * ((b₂ : Int) * b₂)) := by
      grind
    rw [hident]
    have ha1Pos : 0 < (a₁ : Int) := by omega
    have ha2Pos : 0 < (a₂ : Int) := by omega
    have haProd : 0 < (a₁ : Int) * a₁ * ((a₂ : Int) * a₂) :=
      Int.mul_pos (Int.mul_pos ha1Pos ha1Pos) (Int.mul_pos ha2Pos ha2Pos)
    have hbNonneg : 0 ≤ (b₁ : Int) * b₁ * ((b₂ : Int) * b₂) :=
      Int.mul_nonneg (int_sq_nonneg b₁) (int_sq_nonneg b₂)
    omega
  · dsimp [ratEq, pythagoreanVel, ratAdd, ratMul, ratOfInt]; grind

/- Generalized Lagrange Identity and Recursive Summary `⟨P, Q, S⟩` of Nested `CounterHistory` Trees. -/

/-- Recursive tree of nested counter-continuation histories over segments `(a_i, b_i : Int)`
    with `p_i = a_i^2`, `q_i = b_i^2`, and segment proper time `2 * a_i * b_i`. -/
inductive CounterHistory where
  | seg (a b : Int) : CounterHistory
  | seq (h₁ h₂ : CounterHistory) : CounterHistory
  deriving DecidableEq, Repr

/-- Additive summary `⟨P, Q, S⟩ = ⟨∑ a_i^2, ∑ b_i^2, ∑ a_i b_i⟩`. -/
structure HistorySummary where
  P : Int
  Q : Int
  S : Int
  deriving DecidableEq, Repr

def addSummary (s₁ s₂ : HistorySummary) : HistorySummary :=
  { P := s₁.P + s₂.P, Q := s₁.Q + s₂.Q, S := s₁.S + s₂.S }

def historySummary : CounterHistory → HistorySummary
  | .seg a b => { P := a * a, Q := b * b, S := a * b }
  | .seq h₁ h₂ => addSummary (historySummary h₁) (historySummary h₂)

def historyLeaves : CounterHistory → List (Int × Int)
  | .seg a b => [(a, b)]
  | .seq h₁ h₂ => historyLeaves h₁ ++ historyLeaves h₂

def listSummary : List (Int × Int) → HistorySummary
  | [] => { P := 0, Q := 0, S := 0 }
  | (a, b) :: xs => addSummary { P := a * a, Q := b * b, S := a * b } (listSummary xs)

/-- Four `O(1)` observables computed directly from `s : HistorySummary` without re-traversing subtrees. -/
def summaryT (s : HistorySummary) : Int := s.P + s.Q
def summaryX (s : HistorySummary) : Int := s.P - s.Q
def summaryTau (s : HistorySummary) : Int := 2 * s.S
def summaryDeficit (s : HistorySummary) : Int := 4 * (s.P * s.Q - s.S * s.S)

theorem listSummary_append : ∀ (xs ys : List (Int × Int)),
    listSummary (xs ++ ys) = addSummary (listSummary xs) (listSummary ys)
  | [], ys => by
    dsimp [listSummary, addSummary]
    cases hs : listSummary ys with
    | mk P Q S => simp
  | (a, b) :: xs, ys => by
    simp only [List.cons_append, listSummary, listSummary_append xs ys, addSummary]
    congr 1 <;> omega

theorem historySummary_eq_listSummary : ∀ (h : CounterHistory),
    historySummary h = listSummary (historyLeaves h)
  | .seg a b => by simp [historySummary, historyLeaves, listSummary, addSummary]
  | .seq h₁ h₂ => by
    simp only [historySummary, historyLeaves, listSummary_append,
               historySummary_eq_listSummary h₁, historySummary_eq_listSummary h₂]

def crossSqSumHead (a b : Int) : List (Int × Int) → Int
  | [] => 0
  | (a', b') :: rest =>
    (a * b' - a' * b) * (a * b' - a' * b) + crossSqSumHead a b rest

/-- Sum of `(a_i * b_j - a_j * b_i)^2` over all ordered index pairs `i < j` in `xs`. -/
def pairwiseCrossSqSum : List (Int × Int) → Int
  | [] => 0
  | (a, b) :: xs => crossSqSumHead a b xs + pairwiseCrossSqSum xs

theorem crossSqSumHead_eq_summary (a b : Int) :
    ∀ (xs : List (Int × Int)),
      let s := listSummary xs
      crossSqSumHead a b xs = (a * a) * s.Q + (b * b) * s.P - 2 * (a * b) * s.S
  | [] => by simp [crossSqSumHead, listSummary]
  | (a', b') :: rest => by
    have ih := crossSqSumHead_eq_summary a b rest
    dsimp [crossSqSumHead, listSummary, addSummary] at ih ⊢
    grind

theorem lagrange_pq_sub_sq :
    ∀ (xs : List (Int × Int)),
      let s := listSummary xs
      s.P * s.Q - s.S * s.S = pairwiseCrossSqSum xs
  | [] => rfl
  | (a, b) :: xs => by
    have ih := lagrange_pq_sub_sq xs
    have hhead := crossSqSumHead_eq_summary a b xs
    dsimp [listSummary, addSummary, pairwiseCrossSqSum] at ih hhead ⊢
    grind

theorem crossSqSumHead_nonneg (a b : Int) :
    ∀ (xs : List (Int × Int)), 0 ≤ crossSqSumHead a b xs
  | [] => Int.le_refl 0
  | (a', b') :: rest => by
    have hsq := int_sq_nonneg (a * b' - a' * b)
    have ih := crossSqSumHead_nonneg a b rest
    dsimp [crossSqSumHead]; omega

theorem pairwiseCrossSqSum_nonneg :
    ∀ (xs : List (Int × Int)), 0 ≤ pairwiseCrossSqSum xs
  | [] => Int.le_refl 0
  | (a, b) :: xs => by
    have hh := crossSqSumHead_nonneg a b xs
    have ih := pairwiseCrossSqSum_nonneg xs
    dsimp [pairwiseCrossSqSum]; omega

theorem crossSqSumHead_eq_zero_iff (a b : Int) :
    ∀ (xs : List (Int × Int)),
      crossSqSumHead a b xs = 0 ↔
        ∀ j : Fin xs.length, a * (xs[j]).2 = (xs[j]).1 * b
  | [] => ⟨fun _ j => Fin.elim0 j, fun _ => rfl⟩
  | (a', b') :: rest => by
    dsimp [crossSqSumHead]
    have hsqNonneg := int_sq_nonneg (a * b' - a' * b)
    have hrestNonneg := crossSqSumHead_nonneg a b rest
    constructor
    · intro hz j
      have hsq0 : (a * b' - a' * b) * (a * b' - a' * b) = 0 := by omega
      have hrest0 : crossSqSumHead a b rest = 0 := by omega
      match j with
      | ⟨0, _⟩ =>
        rcases Int.mul_eq_zero.mp hsq0 with h0 | h0 <;> (dsimp; omega)
      | ⟨k + 1, hk⟩ =>
        exact (crossSqSumHead_eq_zero_iff a b rest).mp hrest0 ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    · intro hall
      have h0 : a * b' = a' * b := hall ⟨0, Nat.zero_lt_succ rest.length⟩
      have hdiff0 : a * b' - a' * b = 0 := by omega
      have hrest0 : crossSqSumHead a b rest = 0 :=
        (crossSqSumHead_eq_zero_iff a b rest).mpr
          (fun ⟨k, hk⟩ => hall ⟨k + 1, Nat.succ_lt_succ hk⟩)
      rw [hdiff0, hrest0]; rfl

theorem pairwiseCrossSqSum_eq_zero_iff :
    ∀ (xs : List (Int × Int)),
      pairwiseCrossSqSum xs = 0 ↔
        ∀ (i j : Fin xs.length), i.val < j.val →
          (xs[i]).1 * (xs[j]).2 = (xs[j]).1 * (xs[i]).2
  | [] => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | (a, b) :: xs => by
    dsimp [pairwiseCrossSqSum]
    have hhNonneg := crossSqSumHead_nonneg a b xs
    have htNonneg := pairwiseCrossSqSum_nonneg xs
    constructor
    · intro hz i j hij
      have hh0 : crossSqSumHead a b xs = 0 := by omega
      have ht0 : pairwiseCrossSqSum xs = 0 := by omega
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => dsimp at hij; omega
      | ⟨0, _⟩, ⟨k + 1, hk⟩ =>
        exact (crossSqSumHead_eq_zero_iff a b xs).mp hh0 ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      | ⟨_ + 1, _⟩, ⟨0, _⟩ => dsimp at hij; omega
      | ⟨m + 1, hm⟩, ⟨k + 1, hk⟩ =>
        dsimp at hij
        exact (pairwiseCrossSqSum_eq_zero_iff xs).mp ht0
          ⟨m, Nat.lt_of_succ_lt_succ hm⟩ ⟨k, Nat.lt_of_succ_lt_succ hk⟩
          (Nat.lt_of_succ_lt_succ hij)
    · intro hall
      have hh0 : crossSqSumHead a b xs = 0 :=
        (crossSqSumHead_eq_zero_iff a b xs).mpr
          (fun ⟨k, hk⟩ =>
            hall ⟨0, Nat.zero_lt_succ xs.length⟩ ⟨k + 1, Nat.succ_lt_succ hk⟩
              (Nat.zero_lt_succ k))
      have ht0 : pairwiseCrossSqSum xs = 0 :=
        (pairwiseCrossSqSum_eq_zero_iff xs).mpr
          (fun ⟨m, hm⟩ ⟨k, hk⟩ hmk =>
            hall ⟨m + 1, Nat.succ_lt_succ hm⟩ ⟨k + 1, Nat.succ_lt_succ hk⟩
              (Nat.succ_lt_succ hmk))
      rw [hh0, ht0]; rfl

/-- Generalized Lagrange identity and recursive `⟨P, Q, S⟩` history algebra
    (`∀ h₁, h₂ : CounterHistory`, `∀ xs : List (Int × Int)`):
    1. Composition homomorphism `historySummary (.seq h₁ h₂) = ⟨P₁ + P₂, Q₁ + Q₂, S₁ + S₂⟩`
       and subhistory gluing law
       `D(h₁ ∘ h₂) = D(h₁) + D(h₂) + 4 * (P₁ * Q₂ + P₂ * Q₁ - 2 * S₁ * S₂)`;
    2. Generalized Lagrange identity for arbitrary-length segment lists and arbitrary-depth trees:
       `D(xs) = 4 * (P(xs) * Q(xs) - S(xs)^2) = 4 * pairwiseCrossSqSum xs`,
       `(summaryT s)^2 - (summaryX s)^2 - (summaryTau s)^2 = summaryDeficit s`;
    3. Universal proper-time maximality `0 ≤ D(xs)` (`(τ_path)^2 ≤ T^2 - X^2`) and exact
       zero-deficit criterion `D(xs) = 0 ↔ ∀ i < j, a_i * b_j = a_j * b_i`;
    4. Explicit organization contrasts:
       - coupled `[(1, 1)]` (`D = 0, τ_path = 2`) vs split `[(1, 0), (0, 1)]` (`D = 4, τ_path = 0`,
         same `P = 1, Q = 1, T = 2, X = 0`, where `[(1,0),(0,1)]` means `(a,b) = (1,0)` then `(0,1)`);
       - round-trip `[(3, 1), (1, 3)]` (`p:q = 9:1` then `1:9`, `T = 20, X = 0, τ_path = 12 < 20, D = 256`);
       - summary commutativity vs intermediate-shift non-commutativity:
         `seq (seg 3 1) (seg 1 3)` and `seq (seg 1 3) (seg 3 1)` share identical summary `⟨10, 10, 6⟩`,
         yet have opposite intermediate shifts `+8` vs `-8` after their first segment. -/
theorem lagrange_history_deficit_eq_pairwise_squares
    (h₁ h₂ : CounterHistory) (xs : List (Int × Int)) :
    let s₁ := historySummary h₁
    let s₂ := historySummary h₂
    let sSeq := historySummary (.seq h₁ h₂)
    let s := listSummary xs
    -- 1. Summary homomorphism & subhistory deficit gluing:
    (sSeq = { P := s₁.P + s₂.P, Q := s₁.Q + s₂.Q, S := s₁.S + s₂.S }) ∧
    (summaryDeficit sSeq =
      summaryDeficit s₁ + summaryDeficit s₂ +
        4 * (s₁.P * s₂.Q + s₂.P * s₁.Q - 2 * s₁.S * s₂.S)) ∧
    -- 2. Generalized Lagrange identity on lists and trees:
    (summaryDeficit s = 4 * pairwiseCrossSqSum xs) ∧
    (summaryDeficit (historySummary h₁) = 4 * pairwiseCrossSqSum (historyLeaves h₁)) ∧
    (summaryT s * summaryT s - summaryX s * summaryX s - summaryTau s * summaryTau s =
      summaryDeficit s) ∧
    -- 3. Universal non-negativity, `τ_path^2 ≤ T^2 - X^2`, and exact proportionality iff:
    (0 ≤ summaryDeficit s) ∧
    (summaryTau s * summaryTau s ≤ summaryT s * summaryT s - summaryX s * summaryX s) ∧
    (summaryDeficit s = 0 ↔
      ∀ (i j : Fin xs.length), i.val < j.val →
        (xs[i]).1 * (xs[j]).2 = (xs[j]).1 * (xs[i]).2) ∧
    -- 4. Explicit contrasts (`[(1,1)]` vs `[(1,0),(0,1)]`, round-trip `[(3,1),(1,3)]`, `+8` vs `-8`):
    (let sc := listSummary [(1, 1)]
     let ss := listSummary [(1, 0), (0, 1)]
     let srt := listSummary [(3, 1), (1, 3)]
     let hLR := CounterHistory.seq (.seg 3 1) (.seg 1 3)
     let hRL := CounterHistory.seq (.seg 1 3) (.seg 3 1)
     sc.P = 1 ∧ sc.Q = 1 ∧ summaryTau sc = 2 ∧ summaryDeficit sc = 0 ∧
     ss.P = 1 ∧ ss.Q = 1 ∧ summaryTau ss = 0 ∧ summaryDeficit ss = 4 ∧
     summaryT srt = 20 ∧ summaryX srt = 0 ∧ summaryTau srt = 12 ∧ summaryDeficit srt = 256 ∧
     historySummary hLR = { P := 10, Q := 10, S := 6 } ∧
     historySummary hRL = { P := 10, Q := 10, S := 6 } ∧
     summaryX (historySummary (.seg 3 1)) = 8 ∧
     summaryX (historySummary (.seg 1 3)) = -8) := by
  dsimp only
  have hLag := lagrange_pq_sub_sq xs
  have hLagTree := lagrange_pq_sub_sq (historyLeaves h₁)
  have hNonneg := pairwiseCrossSqSum_nonneg xs
  have hTX : summaryT (listSummary xs) * summaryT (listSummary xs) -
      summaryX (listSummary xs) * summaryX (listSummary xs) -
      summaryTau (listSummary xs) * summaryTau (listSummary xs) =
      summaryDeficit (listSummary xs) := by
    dsimp [summaryT, summaryX, summaryTau, summaryDeficit]; grind
  refine ⟨rfl, ?_, ?_, ?_, hTX, ?_, ?_, ?_, by decide⟩
  · dsimp [historySummary, addSummary, summaryDeficit]; grind
  · dsimp [summaryDeficit]; rw [hLag]
  · rw [historySummary_eq_listSummary h₁]; dsimp [summaryDeficit]; rw [hLagTree]
  · dsimp [summaryDeficit]; rw [hLag]; omega
  · have hD0 : 0 ≤ summaryDeficit (listSummary xs) := by
      dsimp [summaryDeficit]; rw [hLag]; omega
    omega
  · dsimp [summaryDeficit]
    rw [hLag]
    constructor
    · intro h4
      have hp0 : pairwiseCrossSqSum xs = 0 := by omega
      exact (pairwiseCrossSqSum_eq_zero_iff xs).mp hp0
    · intro hall
      have hp0 : pairwiseCrossSqSum xs = 0 := (pairwiseCrossSqSum_eq_zero_iff xs).mpr hall
      rw [hp0]; rfl

-- ============================================================================
-- 4. Mixed-Sheet CRT Involutions and Partial-Return Period Factoring
-- ============================================================================

/-- Computable mixed-sheet residue state `x < p * q` with `x ≡ 1 (mod p)` (`+1` sheet) and
    `x ≡ q - 1 (mod q)` (`-1` sheet), constructed directly via `crtInv p q 1` from
    `RelationalSpaceAndSignedZero.lean`. -/
def mixedSheetState (p q : Nat) (hp : 2 < p) (hq : 2 < q) : Nat :=
  (crtInv p q 1 (by omega) (by omega) (by omega)
    (⟨1, by omega⟩, ⟨q - 1, by omega⟩, ⟨0, by omega⟩)).val

theorem gcd_q_sub_two_eq_gcd_two (q : Nat) (hq : 2 < q) :
    Nat.gcd (q - 2) q = Nat.gcd 2 q := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · rcases Nat.gcd_dvd_left (q - 2) q with ⟨a, ha⟩
      rcases Nat.gcd_dvd_right (q - 2) q with ⟨b, hb⟩
      refine ⟨b - a, ?_⟩
      have hsub : Nat.gcd (q - 2) q * (b - a) =
          Nat.gcd (q - 2) q * b - Nat.gcd (q - 2) q * a :=
        Nat.mul_sub_left_distrib _ b a
      omega
    · exact Nat.gcd_dvd_right (q - 2) q
  · apply Nat.dvd_gcd
    · rcases Nat.gcd_dvd_left 2 q with ⟨a, ha⟩
      rcases Nat.gcd_dvd_right 2 q with ⟨b, hb⟩
      refine ⟨b - a, ?_⟩
      have hsub : Nat.gcd 2 q * (b - a) = Nat.gcd 2 q * b - Nat.gcd 2 q * a :=
        Nat.mul_sub_left_distrib _ b a
      omega
    · exact Nat.gcd_dvd_right 2 q

theorem gcd_two_odd {m : Nat} (hOdd : m % 2 = 1) : Nat.gcd 2 m = 1 := by
  rw [Nat.gcd_rec 2 m, hOdd]
  decide

theorem gcd_two_le_two (m : Nat) : Nat.gcd 2 m ≤ 2 :=
  Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left 2 m)

theorem gcd_two_lt_of_gt_two (m : Nat) (hm : 2 < m) : Nat.gcd 2 m < m := by
  have hle := gcd_two_le_two m
  omega

/-- Mixed-sheet CRT involution theorem (`∀ p, q > 2` with `Nat.Coprime p q`, `N = p * q`):
    using `crt_composite_period_ring_isomorphism` from `RelationalSpaceAndSignedZero.lean`,
    `x := mixedSheetState p q hp hq` is the **unique** residue `< N` with `x % p = 1` and
    `x % q = q - 1`, and satisfies:
    1. `x < N`, `x % p = 1`, `x % q = q - 1`, and `∀ y < N, y % p = 1 → y % q = q - 1 → y = x`;
    2. `(x * x) % N = 1`, `x ≠ 1`, and `x ≠ N - 1`;
    3. Universal parity-exact GCD laws:
       `Nat.gcd (x - 1) N = p * Nat.gcd 2 q` and `Nat.gcd (x + 1) N = q * Nat.gcd 2 p`,
       both strict non-trivial divisors `1 < d < N` for all coprime `p, q > 2`;
    4. Odd recovery: `q % 2 = 1 → Nat.gcd (x - 1) N = p` and `p % 2 = 1 → Nat.gcd (x + 1) N = q`. -/
theorem mixed_sheet_involution_exposes_both_factors
    (p q : Nat) (hp : 2 < p) (hq : 2 < q) (hCop : Nat.Coprime p q) :
    let N := p * q
    let x := mixedSheetState p q hp hq
    x < N ∧
    x % p = 1 ∧
    x % q = q - 1 ∧
    (∀ y : Nat, y < N → y % p = 1 → y % q = q - 1 → y = x) ∧
    (x * x) % N = 1 ∧
    x ≠ 1 ∧
    x ≠ N - 1 ∧
    Nat.gcd (x - 1) N = p * Nat.gcd 2 q ∧
    Nat.gcd (x + 1) N = q * Nat.gcd 2 p ∧
    1 < Nat.gcd (x - 1) N ∧ Nat.gcd (x - 1) N < N ∧
    1 < Nat.gcd (x + 1) N ∧ Nat.gcd (x + 1) N < N ∧
    (q % 2 = 1 → Nat.gcd (x - 1) N = p) ∧
    (p % 2 = 1 → Nat.gcd (x + 1) N = q) := by
  dsimp only
  have hpPos : 0 < p := by omega
  have hqPos : 0 < q := by omega
  have h1Pos : 0 < 1 := by decide
  have hCopP1 : Nat.Coprime p 1 := Nat.coprime_one_right p
  have hCopQ1 : Nat.Coprime q 1 := Nat.coprime_one_right q
  rcases crt_composite_period_ring_isomorphism p q 1 hpPos hqPos h1Pos hCop hCopP1 hCopQ1
    with ⟨hRightInv, _, _, _⟩
  let t := crtInv p q 1 hpPos hqPos h1Pos (⟨1, by omega⟩, ⟨q - 1, by omega⟩, ⟨0, h1Pos⟩)
  have htSpec := hRightInv (⟨1, by omega⟩, ⟨q - 1, by omega⟩, ⟨0, h1Pos⟩)
  have hxEq : mixedSheetState p q hp hq = t.val := rfl
  have htLt : t.val < p * q := by
    have hlt1 := t.isLt
    omega
  have hxModP : t.val % p = 1 := congrArg (fun r => r.1.val) htSpec
  have hxModQ : t.val % q = q - 1 := congrArg (fun r => r.2.1.val) htSpec
  have hxUnique : ∀ y : Nat, y < p * q → y % p = 1 → y % q = q - 1 → y = t.val := by
    intro y hyLt hyP hyQ
    let fy : Fin (p * q * 1) := ⟨y, by omega⟩
    have hCrtY : crtMod3 p q 1 hpPos hqPos h1Pos fy =
        crtMod3 p q 1 hpPos hqPos h1Pos t := by
      rw [htSpec]
      apply Prod.ext
      · exact Fin.ext hyP
      · apply Prod.ext
        · exact Fin.ext hyQ
        · exact Fin.ext (by simp [crtMod3])
    exact congrArg Fin.val (crtMod3_injective p q 1 hpPos hqPos h1Pos hCop hCopP1 hCopQ1 fy t hCrtY)
  have hxGe2 : 2 ≤ t.val := by
    by_cases ht2 : t.val < 2
    · rw [Nat.mod_eq_of_lt (by omega : t.val < q)] at hxModQ
      omega
    · omega
  have hxNe1 : t.val ≠ 1 := by omega
  have hxNeNSub1 : t.val ≠ p * q - 1 := by
    intro hEqN1
    have hDecomp : p * q - 1 = p * (q - 1) + (p - 1) := by
      obtain ⟨p', rfl⟩ : ∃ p', p = p' + 3 := ⟨p - 3, by omega⟩
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 3 := ⟨q - 3, by omega⟩
      have hqSub : q' + 3 - 1 = q' + 2 := by omega
      have hpSub : p' + 3 - 1 = p' + 2 := by omega
      rw [hqSub, hpSub]
      have hprod : (p' + 3) * (q' + 3) = (p' + 3) * (q' + 2) + (p' + 3) := by grind
      omega
    have hModN1 : (p * q - 1) % p = p - 1 := by
      rw [hDecomp, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hEqN1, hModN1] at hxModP
    omega
  have hxSqModP : (t.val * t.val) % p = 1 % p := by
    rw [Nat.mul_mod, hxModP]
  have hxSqModQ : (t.val * t.val) % q = 1 % q := by
    rw [Nat.mul_mod, hxModQ]
    have hqm1Sq : (q - 1) * (q - 1) = 1 + (q - 2) * q := by
      obtain ⟨m, rfl⟩ : ∃ m, q = m + 3 := ⟨q - 3, by omega⟩
      grind
    rw [hqm1Sq, Nat.add_mul_mod_self_right]
  have hxSqModN : (t.val * t.val) % (p * q) = 1 := by
    have hNgt4 : 9 ≤ p * q := Nat.mul_le_mul (by omega : 3 ≤ p) (by omega : 3 ≤ q)
    have hModLt : (t.val * t.val) % (p * q) < p * q :=
      Nat.mod_lt _ (Nat.mul_pos hpPos hqPos)
    let sSq : Fin (p * q * 1) := ⟨(t.val * t.val) % (p * q), by omega⟩
    let s1  : Fin (p * q * 1) := ⟨1, by omega⟩
    have hModNP : ((t.val * t.val) % (p * q)) % p = 1 % p := by
      rw [Nat.mod_mod_of_dvd _ ⟨q, rfl⟩]
      exact hxSqModP
    have hModNQ : ((t.val * t.val) % (p * q)) % q = 1 % q := by
      rw [Nat.mod_mod_of_dvd _ ⟨p, Nat.mul_comm p q⟩]
      exact hxSqModQ
    have hCrtEq : crtMod3 p q 1 hpPos hqPos h1Pos sSq = crtMod3 p q 1 hpPos hqPos h1Pos s1 := by
      apply Prod.ext
      · exact Fin.ext hModNP
      · apply Prod.ext
        · exact Fin.ext hModNQ
        · exact Fin.ext (by simp [crtMod3])
    have hsEq := crtMod3_injective p q 1 hpPos hqPos h1Pos hCop hCopP1 hCopQ1 sSq s1 hCrtEq
    exact congrArg Fin.val hsEq
  -- Factor `x - 1 = p * k`:
  have hPdivSub1 : p ∣ (t.val - 1) := by
    have h1Mod : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
    exact dvd_sub_of_mod_eq (by omega : 1 ≤ t.val) (by rw [h1Mod, hxModP])
  rcases hPdivSub1 with ⟨k, hkSub1⟩
  have hGcdSub1 : Nat.gcd (t.val - 1) (p * q) = p * Nat.gcd 2 q := by
    have hCancel : Nat.gcd k q = Nat.gcd (t.val - 1) q := by
      rw [← hCop.gcd_mul_left_cancel k, ← hkSub1]
    have hModSub1Q : (t.val - 1) % q = q - 2 := by
      have hdiv := Nat.div_add_mod t.val q
      rw [hxModQ] at hdiv
      have hsub : t.val - 1 = (q - 2) + (t.val / q) * q := by
        have hcomm : q * (t.val / q) = (t.val / q) * q := Nat.mul_comm _ _
        omega
      rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hGcdQ : Nat.gcd (t.val - 1) q = Nat.gcd 2 q := by
      rw [Nat.gcd_comm (t.val - 1) q, Nat.gcd_rec q (t.val - 1), hModSub1Q,
          gcd_q_sub_two_eq_gcd_two q hq]
    rw [hkSub1, Nat.gcd_mul_left p k q, hCancel, hGcdQ]
  -- Factor `x + 1 = l * q`:
  have hQdivAdd1 : q ∣ (t.val + 1) := by
    refine ⟨t.val / q + 1, ?_⟩
    have hdiv := Nat.div_add_mod t.val q
    rw [hxModQ] at hdiv
    have hdist : q * (t.val / q + 1) = q * (t.val / q) + q := by grind
    omega
  rcases hQdivAdd1 with ⟨l, hlAdd1⟩
  have hGcdAdd1 : Nat.gcd (t.val + 1) (p * q) = q * Nat.gcd 2 p := by
    have hlComm : t.val + 1 = l * q := by rw [hlAdd1, Nat.mul_comm]
    have hCancel : Nat.gcd l p = Nat.gcd (t.val + 1) p := by
      rw [← hCop.symm.gcd_mul_right_cancel l, ← hlComm]
    have hModAdd1P : (t.val + 1) % p = 2 := by
      have hdiv := Nat.div_add_mod t.val p
      rw [hxModP] at hdiv
      have hadd : t.val + 1 = 2 + (t.val / p) * p := by
        have hcomm : p * (t.val / p) = (t.val / p) * p := Nat.mul_comm _ _
        omega
      rw [hadd, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hGcdP : Nat.gcd (t.val + 1) p = Nat.gcd 2 p := by
      rw [Nat.gcd_comm (t.val + 1) p, Nat.gcd_rec p (t.val + 1), hModAdd1P]
    rw [hlComm, Nat.gcd_mul_right l q p, hCancel, hGcdP, Nat.mul_comm]
  have hGcd2QPos : 1 ≤ Nat.gcd 2 q := by
    have hdvd : Nat.gcd 2 q ∣ 2 := Nat.gcd_dvd_left 2 q
    have hne0 : Nat.gcd 2 q ≠ 0 := by
      intro hz; rw [hz] at hdvd; rcases hdvd with ⟨_, hm⟩; omega
    omega
  have hGcd2PPos : 1 ≤ Nat.gcd 2 p := by
    have hdvd : Nat.gcd 2 p ∣ 2 := Nat.gcd_dvd_left 2 p
    have hne0 : Nat.gcd 2 p ≠ 0 := by
      intro hz; rw [hz] at hdvd; rcases hdvd with ⟨_, hm⟩; omega
    omega
  have hSub1Gt1 : 1 < Nat.gcd (t.val - 1) (p * q) := by
    rw [hGcdSub1]
    have : p * 1 ≤ p * Nat.gcd 2 q := Nat.mul_le_mul_left p hGcd2QPos
    omega
  have hSub1LtN : Nat.gcd (t.val - 1) (p * q) < p * q := by
    rw [hGcdSub1]
    exact Nat.mul_lt_mul_of_pos_left (gcd_two_lt_of_gt_two q hq) hpPos
  have hAdd1Gt1 : 1 < Nat.gcd (t.val + 1) (p * q) := by
    rw [hGcdAdd1]
    have : q * 1 ≤ q * Nat.gcd 2 p := Nat.mul_le_mul_left q hGcd2PPos
    omega
  have hAdd1LtN : Nat.gcd (t.val + 1) (p * q) < p * q := by
    rw [hGcdAdd1, Nat.mul_comm q (Nat.gcd 2 p)]
    exact Nat.mul_lt_mul_of_pos_right (gcd_two_lt_of_gt_two p hp) hqPos
  rw [hxEq]
  refine ⟨htLt, hxModP, hxModQ, hxUnique, hxSqModN, hxNe1, hxNeNSub1, hGcdSub1, hGcdAdd1,
          hSub1Gt1, hSub1LtN, hAdd1Gt1, hAdd1LtN, ?_, ?_⟩
  · intro hqOdd
    rw [hGcdSub1, gcd_two_odd hqOdd, Nat.mul_one]
  · intro hpOdd
    rw [hGcdAdd1, gcd_two_odd hpOdd, Nat.mul_one]

/-- Explicit even-parity boundary checks (`p = 3, q = 4, N = 12 → x = 7, gcd(6, 12) = 6` and
    `p = 4, q = 5, N = 20 → x = 9, gcd(10, 20) = 10`). -/
theorem even_factor_mixed_sheet_boundary_example :
    let x12 := mixedSheetState 3 4 (by decide) (by decide)
    let x20 := mixedSheetState 4 5 (by decide) (by decide)
    (x12 == 7) &&
    ((x12 * x12) % 12 == 1) &&
    (Nat.gcd (x12 - 1) 12 == 6) &&
    (Nat.gcd (x12 + 1) 12 == 4) &&
    (x20 == 9) &&
    ((x20 * x20) % 20 == 1) &&
    (Nat.gcd (x20 - 1) 20 == 4) &&
    (Nat.gcd (x20 + 1) 20 == 10) = true := by
  decide

theorem mod_eq_of_dvd_natAbs_sub {x y q : Nat}
    (hdvd : q ∣ Int.natAbs ((x : Int) - (y : Int))) :
    x % q = y % q := by
  rcases hdvd with ⟨k, hk⟩
  by_cases hle : x ≤ y
  · have habs : Int.natAbs ((x : Int) - (y : Int)) = y - x := by omega
    rw [habs] at hk
    have hy : y = x + k * q := by
      have hcomm : q * k = k * q := Nat.mul_comm q k
      omega
    rw [hy, Nat.add_mul_mod_self_right]
  · have habs : Int.natAbs ((x : Int) - (y : Int)) = x - y := by omega
    rw [habs] at hk
    have hx : x = y + k * q := by
      have hcomm : q * k = k * q := Nat.mul_comm q k
      omega
    rw [hx, Nat.add_mul_mod_self_right]

/-- Universal partial-return factoring theorem (`∀ p, q > 1` with `Nat.Coprime p q`, `∀ x, y : Nat`):
    whenever `x % p = y % p` while `x % q ≠ y % q`,
    `d := Nat.gcd (Int.natAbs ((x : Int) - (y : Int))) (p * q)` satisfies
    `1 < d ∧ d < N ∧ p ∣ d ∧ d ∣ N`. -/
theorem partial_return_exposes_factor
    (p q : Nat) (hp : 1 < p) (hq : 1 < q) (_hCop : Nat.Coprime p q)
    (x y : Nat)
    (hMatchP : x % p = y % p)
    (hDiffQ  : x % q ≠ y % q) :
    let N := p * q
    let delta := Int.natAbs ((x : Int) - (y : Int))
    let d := Nat.gcd delta N
    1 < d ∧ d < N ∧ p ∣ d ∧ d ∣ N := by
  dsimp only
  let delta := Int.natAbs ((x : Int) - (y : Int))
  let d := Nat.gcd delta (p * q)
  have hPdivDelta : p ∣ delta := by
    by_cases hle : x ≤ y
    · have habs : delta = y - x := by dsimp [delta]; omega
      rw [habs]
      exact dvd_sub_of_mod_eq hle hMatchP
    · have hle2 : y ≤ x := by omega
      have habs : delta = x - y := by dsimp [delta]; omega
      rw [habs]
      exact dvd_sub_of_mod_eq hle2 hMatchP.symm
  have hPdivD : p ∣ d := Nat.dvd_gcd hPdivDelta ⟨q, rfl⟩
  have hDdivN : d ∣ p * q := Nat.gcd_dvd_right delta (p * q)
  have hNpos : 0 < p * q := Nat.mul_pos (by omega) (by omega)
  have hdLeN : d ≤ p * q := Nat.le_of_dvd hNpos hDdivN
  have hdPos : 0 < d := by
    by_cases hd0 : d = 0
    · exfalso
      rw [hd0] at hDdivN
      rcases hDdivN with ⟨_, hm⟩; omega
    · omega
  have hpLeD : p ≤ d := Nat.le_of_dvd hdPos hPdivD
  have hdGt1 : 1 < d := by omega
  have hdNeN : d ≠ p * q := by
    intro hdEqN
    have hNdivDelta : p * q ∣ delta := by
      rw [← hdEqN]
      exact Nat.gcd_dvd_left delta (p * q)
    have hQdivDelta : q ∣ delta := by
      rcases hNdivDelta with ⟨m, hm⟩
      exact ⟨p * m, by grind⟩
    exact hDiffQ (mod_eq_of_dvd_natAbs_sub hQdivDelta)
  have hdLtN : d < p * q := by omega
  exact ⟨hdGt1, hdLtN, hPdivD, hDdivN⟩

end PeriodicInertia
