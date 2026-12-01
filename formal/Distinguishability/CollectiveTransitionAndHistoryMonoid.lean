import Distinguishability.RelayGenesisAndCausalTime
import Distinguishability.ActiveReturns

namespace Distinguishability

/-!
# Collective Transition Boundaries, Irrevocable Escrow, Causal History Monoid, and Memory Payoff

This 32nd module of `Distinguishability` provides the exact discrete mathematical foundations for the
`GENESIS III` mechanisms in `pm` (`src/genesis/collective.rs` and
`observer/src/fabric/genesis/history.rs`), strictly adhering to pure Lean 4 kernel verification
(`0` external packages, `0%` floating-point arithmetic, restrained mathematical terminology):

1. **Single-carrier transfer boundary and leaderless decomposition of locked contours (`Modes 1, 2, 4, 5`):**
   - `saturated_single_carrier_zero_moves`: on any finite vessel system with saturated capacities
     `∀ v, countAt loc v = cap v` (`0` free berths and `0` transient latches), every placement
     `loc'` respecting `∀ v, countAt loc' v ≤ cap v` and moving at most `1` carrier
     (`movedCount loc loc' ≤ 1`) satisfies `loc' = loc` (`0` moves regardless of any local
     coordination flags);
   - `single_latch_unlocks_saturated_cycle_single_steps`: adding just `1` transient latch slot
     (`Mode 2`) unlocks every saturated `k`-ring (`k ≥ 2`) via `k + 1` purely single-carrier steps;
   - `saturated_transition_zero_flow_balance_and_unit_cycles`: on any saturated system, preserving
     `countAt loc' v = cap v` (or `≤ cap v`) is equivalent to zero per-vessel flow balance
     `inCount loc loc' v = outCount loc loc' v`, and at `cap v = 1` every nontrivial transition
     `loc' ≠ loc` decomposes into simple closed cycles of length `k ≥ 2`;
   - `mutual_lock_cycle_disjointness_and_leaderless_shift`: under symmetric berth locking
     `lockedSucc a = some b ↔ lockedPred b = some a` (`in-degree ≤ 1`, `out-degree ≤ 1`), distinct
     simple closed chains share zero berths, and the cyclic shift `cycleShift` along any closed
     ring is invariant under arbitrary list rotation `rotateList r` (no leader election required).

2. **Irrevocability of `CommittedEscrow`, replay immunity, and `P_cap = 1` mailbox deadlock:**
   - `four_ring_neighbor_check_counterexample`: on a 4-ring `A -> B -> C -> D -> A`, `A` can see
     itself and both immediate neighbors `D` and `B` locally ready while `C` is unready or has
     retargeted, so shifting from a 1-hop neighbor check around `A` violates berth conservation;
   - `escrow_irrevocability_and_confirmed_collective_shift_safety`: formalizes `CommittedEscrow`
     with per-berth `epoch` and the **indivisible composite transition primitive**
     `applyConfirmedCollectiveShift`, proving berth conservation `0 ≤ countAt ≤ cap`, rotation
     invariance, atomic `+1` epoch advance across the entire closed contour, and impossibility of
     replay from stale confirmations;
   - `probe_buffer_pcap_one_deadlock_vs_pcap_k_full_traversal`: under one and the same bounded FIFO
     mailbox step `forwardOneProbeHop P_cap` (`k ≥ 2`, zero cell swapping, zero overwriting of
     active marks), `P_cap = 1` yields `0` probe advances under **every** finite activation
     schedule, whereas `P_cap ≥ k` with `(origin, epoch)` deduplication completes full ring
     traversal of all `k` probes in `k` rounds (`k * k` link forwardings, `0` drops).

3. **Non-commutative causal history monoid `⟨P, Q, S, J⟩` (`J` = oriented order invariant of a fixed
   history) and composite-fusion contrast for `D = 4(PQ - S^2)`:**
   - exact monoid associativity, neutral element `⟨0, 0, 0, 0⟩`, equality of recursive tree fold
     with `∑_{i < j} (p_i * q_j - q_i * p_j)`, commutator `2 * (P₁ * Q₂ - Q₁ * P₂)`, reversal
     antisymmetry `J(xs.reverse) = -J(xs)`, palindromic cancellation, calibration contrasts
     (`[(9,1,3),(1,9,3)]` vs reverse, `AAB / ABA / BAA`, `3:1 -> 1:3 -> 3:1`, and the shared
     4-summary boundary `AABBA` vs `ABAAB`), plus `D = 4 * T_A * T_B > 0` on unbound primary steps
     vs `D = 0, J = 0` on `m`-fold repetition of a born bilateral composite share.

4. **Exact integer memory break-even threshold `E(n) = n * (w₀ - w₁) - C`:**
   - strict monotonicity `n₁ < n₂ → E(n₁) < E(n₂)` and exact break-even equivalence
     `0 < E(n) ↔ C / (w₀ - w₁) + 1 ≤ n` (`∀ w₀, w₁, C, n : Nat` with `w₁ < w₀`).
-/

-- ============================================================================
-- 1. Single-Carrier Transfer Boundary and Leaderless Cycle Decomposition
-- ============================================================================

theorem getElem_congr_idx {α : Type} (xs : List α) {i j : Nat}
    (h : i = j) (hi : i < xs.length) (hj : j < xs.length) :
    xs[i]'hi = xs[j]'hj := by
  subst h; rfl

theorem advance_succ {α : Type} (step : α → α) (n : Nat) (s : α) :
    advance step (n + 1) s = step (advance step n s) := by
  rw [advance_add]
  rfl

theorem ite_true_eq {α : Type} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  split
  · rfl
  · rename_i hn; exact absurd h hn

theorem ite_false_eq {α : Type} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b := by
  split
  · rename_i hp; exact absurd hp h
  · rfl

theorem mod_add_one_mod (x n : Nat) (hn : 1 < n) :
    (x % n + 1) % n = (x + 1) % n := by
  have h1 : 1 = 1 % n := (Nat.mod_eq_of_lt hn).symm
  calc
    (x % n + 1) % n = (x % n + 1 % n) % n := congrArg (fun u => (x % n + u) % n) h1
    _ = (x + 1) % n := (Nat.add_mod x 1 n).symm

theorem getElem1_of_eq_cons2 {α : Type} {xs : List α} {a b : α} {tail : List α}
    (h : xs = a :: b :: tail) (h1 : 1 < xs.length) : xs[1]'h1 = b := by
  subst h; rfl

/-- Recursive exact count of indices `i : Fin n` satisfying boolean predicate `p`. -/
def countFin : ∀ {n : Nat}, (Fin n → Bool) → Nat
  | 0, _ => 0
  | _ + 1, p => (if p 0 then 1 else 0) + countFin (fun i => p i.succ)

theorem filter_finRange_succ {n : Nat} (p : Fin (n + 1) → Bool) :
    ((List.finRange (n + 1)).filter p).length =
      (if p 0 then 1 else 0) +
        ((List.finRange n).filter (fun i => p i.succ)).length := by
  rw [List.finRange_succ, List.filter_cons, List.filter_map]
  cases h0 : p 0
  · simp [Function.comp_def]
  · simp [Function.comp_def]; omega

/-- `countFin p` equals the cardinality `((List.finRange n).filter p).length`. -/
theorem countFin_eq_filter_finRange :
    ∀ {n : Nat} (p : Fin n → Bool),
      countFin p = ((List.finRange n).filter p).length
  | 0, _ => rfl
  | n + 1, p => by
    rw [filter_finRange_succ, ← countFin_eq_filter_finRange (fun i => p i.succ)]
    rfl

theorem countFin_ext :
    ∀ {n : Nat} (p q : Fin n → Bool), (∀ i, p i = q i) → countFin p = countFin q
  | 0, _, _, _ => rfl
  | _ + 1, p, q, h => by
    unfold countFin
    have h0 := h 0
    have ht := countFin_ext (fun i => p i.succ) (fun i => q i.succ) (fun i => h i.succ)
    rw [h0, ht]

theorem countFin_eq_zero_iff :
    ∀ {n : Nat} (p : Fin n → Bool), countFin p = 0 ↔ ∀ i : Fin n, p i = false
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | n + 1, p => by
    unfold countFin
    have ih := countFin_eq_zero_iff (fun i : Fin n => p i.succ)
    constructor
    · intro hz i
      cases h0 : p 0
      · rw [h0] at hz
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hz
        match i with
        | ⟨0, _⟩ => exact h0
        | ⟨k + 1, hk⟩ => exact ih.mp hz ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      · rw [h0] at hz
        simp only [↓reduceIte] at hz
        omega
    · intro hall
      have h0 : p 0 = false := hall 0
      have htail : countFin (fun i : Fin n => p i.succ) = 0 :=
        ih.mpr (fun i => hall i.succ)
      rw [h0, htail]
      rfl

theorem countFin_pos_of_true :
    ∀ {n : Nat} (p : Fin n → Bool) (i : Fin n), p i = true → 1 ≤ countFin p
  | 0, _, i, _ => Fin.elim0 i
  | n + 1, p, ⟨0, _⟩, hi => by
    unfold countFin
    have h0 : p 0 = true := hi
    rw [h0]
    simp only [↓reduceIte]
    omega
  | n + 1, p, ⟨k + 1, hk⟩, hi => by
    unfold countFin
    have ih := countFin_pos_of_true (fun j : Fin n => p j.succ) ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hi
    omega

theorem countFin_ge_two_of_two :
    ∀ {n : Nat} (p : Fin n → Bool) (i j : Fin n),
      i ≠ j → p i = true → p j = true → 2 ≤ countFin p
  | 0, _, i, _, _, _, _ => Fin.elim0 i
  | n + 1, p, ⟨0, _⟩, ⟨0, _⟩, hne, _, _ => absurd rfl hne
  | n + 1, p, ⟨0, _⟩, ⟨k + 1, hk⟩, _, hi, hj => by
    unfold countFin
    have h0 : p 0 = true := hi
    have h1 := countFin_pos_of_true (fun r : Fin n => p r.succ) ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hj
    rw [h0]; simp only [↓reduceIte]; omega
  | n + 1, p, ⟨k + 1, hk⟩, ⟨0, _⟩, _, hi, hj => by
    unfold countFin
    have h0 : p 0 = true := hj
    have h1 := countFin_pos_of_true (fun r : Fin n => p r.succ) ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hi
    rw [h0]; simp only [↓reduceIte]; omega
  | n + 1, p, ⟨k₁ + 1, hk₁⟩, ⟨k₂ + 1, hk₂⟩, hne, hi, hj => by
    unfold countFin
    have hne' : (⟨k₁, Nat.lt_of_succ_lt_succ hk₁⟩ : Fin n) ≠ ⟨k₂, Nat.lt_of_succ_lt_succ hk₂⟩ := by
      intro heq
      have hk12 : k₁ = k₂ := congrArg Fin.val heq
      subst hk12
      exact hne rfl
    have ih := countFin_ge_two_of_two (fun r : Fin n => p r.succ) _ _ hne' hi hj
    omega

/-- Computable witness finder whenever `0 < countFin p` (`0` choice needed). -/
def findFin : ∀ {n : Nat} (p : Fin n → Bool), 0 < countFin p → { j : Fin n // p j = true }
  | 0, _, h => nomatch h
  | n + 1, p, h =>
    if h0 : p 0 = true then
      ⟨0, h0⟩
    else
      let sub := findFin (fun i => p i.succ) (by
        unfold countFin at h
        cases hp : p 0
        · rw [hp] at h; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h; exact h
        · exact absurd hp h0)
      ⟨sub.1.succ, sub.2⟩

/-- Number of carriers currently placed on vessel `v`. -/
def countAt {K V : Nat} (loc : Fin K → Fin V) (v : Fin V) : Nat :=
  countFin (fun i => loc i == v)

/-- Number of carriers changing vessel between `loc` and `loc'`. -/
def movedCount {K V : Nat} (loc loc' : Fin K → Fin V) : Nat :=
  countFin (fun i => loc' i != loc i)

/-- Incoming carriers entering vessel `v` from `u ≠ v`. -/
def inCount {K V : Nat} (loc loc' : Fin K → Fin V) (v : Fin V) : Nat :=
  countFin (fun i => (loc i != v) && (loc' i == v))

/-- Outgoing carriers leaving vessel `v` to `w ≠ v`. -/
def outCount {K V : Nat} (loc loc' : Fin K → Fin V) (v : Fin V) : Nat :=
  countFin (fun i => (loc i == v) && (loc' i != v))

/-- Carriers remaining on vessel `v` across `loc → loc'`. -/
def stayCount {K V : Nat} (loc loc' : Fin K → Fin V) (v : Fin V) : Nat :=
  countFin (fun i => (loc i == v) && (loc' i == v))

theorem bool_disjoint_or_count (a b : Bool) (h : a = true → b = false) :
    (if (a || b) = true then 1 else 0) =
      (if a = true then 1 else 0) + (if b = true then 1 else 0) := by
  cases a <;> cases b
  · rfl
  · rfl
  · rfl
  · exfalso; have hb := h rfl; nomatch hb

theorem bool_and_not_right_disj (a b : Bool) :
    (a && b) = true → (a && !b) = false := by
  cases a <;> cases b <;> decide

theorem bool_and_not_left_disj (a b : Bool) :
    (a && b) = true → (!a && b) = false := by
  cases a <;> cases b <;> decide

theorem countFin_disjoint_or :
    ∀ {n : Nat} (p q : Fin n → Bool),
      (∀ i, p i = true → q i = false) →
      countFin (fun i => p i || q i) = countFin p + countFin q
  | 0, _, _, _ => rfl
  | n + 1, p, q, hdisj => by
    unfold countFin
    dsimp only
    have ih := countFin_disjoint_or (fun i : Fin n => p i.succ) (fun i : Fin n => q i.succ)
      (fun i hp => hdisj i.succ hp)
    rw [ih, bool_disjoint_or_count (p 0) (q 0) (hdisj 0)]
    omega

theorem countAt_eq_stay_add_out {K V : Nat} (loc loc' : Fin K → Fin V) (v : Fin V) :
    countAt loc v = stayCount loc loc' v + outCount loc loc' v := by
  unfold countAt stayCount outCount
  rw [← countFin_disjoint_or]
  · apply countFin_ext
    intro i
    unfold bne
    cases (loc i == v) <;> cases (loc' i == v) <;> rfl
  · intro i hs
    exact bool_and_not_right_disj (loc i == v) (loc' i == v) hs

theorem countAt_next_eq_stay_add_in {K V : Nat} (loc loc' : Fin K → Fin V) (v : Fin V) :
    countAt loc' v = stayCount loc loc' v + inCount loc loc' v := by
  unfold countAt stayCount inCount
  rw [← countFin_disjoint_or]
  · apply countFin_ext
    intro i
    unfold bne
    cases (loc i == v) <;> cases (loc' i == v) <;> rfl
  · intro i hs
    exact bool_and_not_left_disj (loc i == v) (loc' i == v) hs

/-- Universal per-vessel flow conservation across any placement transition `loc → loc'`:
    `countAt loc' v + outCount loc loc' v = countAt loc v + inCount loc loc' v`. -/
theorem countAt_flow_balance {K V : Nat} (loc loc' : Fin K → Fin V) (v : Fin V) :
    countAt loc' v + outCount loc loc' v = countAt loc v + inCount loc loc' v := by
  have h1 := countAt_eq_stay_add_out loc loc' v
  have h2 := countAt_next_eq_stay_add_in loc loc' v
  omega

/-- Finite sum over `Fin n` in `Nat`. -/
def sumNatFin : ∀ {n : Nat}, (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f 0 + sumNatFin (fun i => f i.succ)

theorem sumNatFin_add :
    ∀ {n : Nat} (f g : Fin n → Nat),
      sumNatFin (fun i => f i + g i) = sumNatFin f + sumNatFin g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    unfold sumNatFin
    dsimp only
    rw [sumNatFin_add (fun i => f i.succ) (fun i => g i.succ)]
    omega

theorem sumNatFin_eq_zero_of_all_zero :
    ∀ {n : Nat} (f : Fin n → Nat), (∀ i, f i = 0) → sumNatFin f = 0
  | 0, _, _ => rfl
  | _ + 1, f, h => by
    unfold sumNatFin
    rw [h 0, sumNatFin_eq_zero_of_all_zero (fun i => f i.succ) (fun i => h i.succ)]

theorem sumNatFin_delta :
    ∀ {n : Nat} (target : Fin n),
      sumNatFin (fun v : Fin n => if target == v then 1 else 0) = 1
  | 0, target => Fin.elim0 target
  | n + 1, ⟨0, _⟩ => by
    unfold sumNatFin
    dsimp only
    have h0 : ((⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) == (0 : Fin (n + 1))) = true := rfl
    have htail : sumNatFin (fun i : Fin n =>
        if (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) == i.succ then 1 else 0) = 0 := by
      apply sumNatFin_eq_zero_of_all_zero
      intro v
      have hne : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ v.succ := by
        intro he; have hv : 0 = v.val + 1 := congrArg Fin.val he; omega
      rw [beq_false_of_ne hne]
      rfl
    rw [h0, htail]; rfl
  | n + 1, ⟨k + 1, hk⟩ => by
    unfold sumNatFin
    dsimp only
    have hf : ((⟨k + 1, hk⟩ : Fin (n + 1)) == (0 : Fin (n + 1))) = false := by
      apply beq_false_of_ne
      intro h; have hv : k + 1 = 0 := congrArg Fin.val h; omega
    have hsucc : (fun i : Fin n =>
        if (⟨k + 1, hk⟩ : Fin (n + 1)) == i.succ then 1 else 0) =
        (fun v : Fin n => if (⟨k, Nat.lt_of_succ_lt_succ hk⟩ : Fin n) == v then 1 else 0) := by
      funext v
      cases v with
      | mk m hm =>
        by_cases hkm : k = m
        · subst hkm; simp
        · have h1 : ((⟨k + 1, hk⟩ : Fin (n + 1)) == ⟨m + 1, Nat.succ_lt_succ hm⟩) = false :=
            beq_false_of_ne (fun he => hkm (by have hv : k + 1 = m + 1 := congrArg Fin.val he; omega))
          have h2 : ((⟨k, Nat.lt_of_succ_lt_succ hk⟩ : Fin n) == ⟨m, hm⟩) = false :=
            beq_false_of_ne (fun he => hkm (congrArg Fin.val he))
          change (if (⟨k + 1, hk⟩ : Fin (n + 1)) == ⟨m + 1, Nat.succ_lt_succ hm⟩ then 1 else 0) = _
          rw [h1, h2]
    rw [hf, hsucc, sumNatFin_delta ⟨k, Nat.lt_of_succ_lt_succ hk⟩]
    rfl

/-- Total carrier count across all `V` vessels equals `K`. -/
theorem sumNatFin_countAt :
    ∀ {K V : Nat} (loc : Fin K → Fin V),
      sumNatFin (fun v => countAt loc v) = K
  | 0, _, _ => sumNatFin_eq_zero_of_all_zero _ (fun _ => rfl)
  | K + 1, V, loc => by
    have hsplit : (fun v : Fin V => countAt loc v) =
        (fun v : Fin V => (if loc 0 == v then 1 else 0) +
          countAt (fun i : Fin K => loc i.succ) v) := by
      funext v; rfl
    rw [hsplit, sumNatFin_add, sumNatFin_delta (loc 0),
        sumNatFin_countAt (fun i : Fin K => loc i.succ)]
    omega

theorem sumNatFin_le_of_le :
    ∀ {n : Nat} (f g : Fin n → Nat), (∀ i, f i ≤ g i) → sumNatFin f ≤ sumNatFin g
  | 0, _, _, _ => Nat.le_refl 0
  | _ + 1, f, g, h => by
    unfold sumNatFin
    have h0 := h 0
    have ih := sumNatFin_le_of_le (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ)
    omega

theorem sumNatFin_eq_pointwise_of_le :
    ∀ {n : Nat} (f g : Fin n → Nat),
      (∀ i, f i ≤ g i) → sumNatFin f = sumNatFin g → ∀ i, f i = g i
  | 0, _, _, _, _, i => Fin.elim0 i
  | n + 1, f, g, hle, hsum, i => by
    unfold sumNatFin at hsum
    have h0 : f 0 ≤ g 0 := hle 0
    have htailLe := sumNatFin_le_of_le (fun j : Fin n => f j.succ) (fun j : Fin n => g j.succ)
      (fun j => hle j.succ)
    match i with
    | ⟨0, _⟩ =>
      change f 0 = g 0
      omega
    | ⟨k + 1, hk⟩ =>
      exact sumNatFin_eq_pointwise_of_le (fun j : Fin n => f j.succ) (fun j : Fin n => g j.succ)
        (fun j => hle j.succ) (by omega) ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- On a saturated system (`∀ v, countAt loc v = cap v`), any capacity-valid placement `loc'`
    (`∀ v, countAt loc' v ≤ cap v`) remains saturated on every vessel (`∀ v, countAt loc' v = cap v`). -/
theorem saturated_le_cap_forces_eq_cap {K V : Nat}
    (cap : Fin V → Nat) (loc loc' : Fin K → Fin V)
    (hSat : ∀ v, countAt loc v = cap v)
    (hCap : ∀ v, countAt loc' v ≤ cap v) :
    ∀ v, countAt loc' v = cap v := by
  have hSumCap : sumNatFin cap = K := by
    have hEq : cap = fun v => countAt loc v := funext (fun v => (hSat v).symm)
    rw [hEq]
    exact sumNatFin_countAt loc
  exact sumNatFin_eq_pointwise_of_le (fun v => countAt loc' v) cap hCap
    (by rw [sumNatFin_countAt loc', hSumCap])

/-- **Theorem 1.1a (`Mode 1 / Mode 5` Single-Carrier Impossibility under Saturation):**
    When every vessel is saturated (`∀ v, countAt loc v = cap v`, i.e. `0` free berths and `0`
    transient latches), **every** transition `loc' : Fin K → Fin V` that respects `∀ v, countAt loc' v ≤ cap v`
    and moves at most one carrier (`movedCount loc loc' ≤ 1`, equivalently
    `((List.finRange K).filter (fun i => decide (loc' i ≠ loc i))).length ≤ 1`) satisfies
    `loc' = loc` (`0` carrier moves, regardless of any local coordination flag state `localFlags`). -/
theorem saturated_single_carrier_zero_moves {K V : Nat} {Flags : Type}
    (cap : Fin V → Nat) (loc loc' : Fin K → Fin V) (_localFlags : Flags)
    (hSat : ∀ v, countAt loc v = cap v)
    (hCap : ∀ v, countAt loc' v ≤ cap v)
    (hMoveLe1 : movedCount loc loc' ≤ 1) :
    loc' = loc ∧
    movedCount loc loc' = 0 ∧
    ((List.finRange K).filter (fun i => decide (loc' i ≠ loc i))).length = 0 := by
  have hMovedEq : movedCount loc loc' = 0 := by
    cases hm : movedCount loc loc' with
    | zero => rfl
    | succ m =>
      exfalso
      have hm0 : m = 0 := by omega
      subst hm0
      have hpos : 0 < movedCount loc loc' := by omega
      rcases findFin (fun i => loc' i != loc i) hpos with ⟨i₀, hi₀⟩
      have hne₀ : loc' i₀ ≠ loc i₀ := by
        intro heq; simp [heq, bne] at hi₀
      let w : Fin V := loc' i₀
      have hOtherSame : ∀ j : Fin K, j ≠ i₀ → loc' j = loc j := by
        intro j hjne
        by_cases hdiff : loc' j = loc j
        · exact hdiff
        · exfalso
          have hjTrue : (loc' j != loc j) = true := bne_iff_ne.mpr hdiff
          have hge2 := countFin_ge_two_of_two (fun r => loc' r != loc r) i₀ j hjne.symm hi₀ hjTrue
          change 2 ≤ movedCount loc loc' at hge2
          omega
      have hInPos : 1 ≤ inCount loc loc' w := by
        apply countFin_pos_of_true _ i₀
        have h1 : (loc i₀ != w) = true := bne_iff_ne.mpr (Ne.symm hne₀)
        simp [w, h1]
      have hOutZero : outCount loc loc' w = 0 := by
        apply (countFin_eq_zero_iff _).mpr
        intro j
        by_cases hji : j = i₀
        · subst hji
          have hf : (loc j == w) = false := beq_false_of_ne (Ne.symm hne₀)
          simp [hf]
        · have hsame := hOtherSame j hji
          simp [hsame, bne]
      have hBal := countAt_flow_balance loc loc' w
      have hSatW := hSat w
      have hCapW := hCap w
      omega
  have hFunEq : loc' = loc := by
    funext i
    have hall := (countFin_eq_zero_iff (fun j => loc' j != loc j)).mp hMovedEq i
    cases hbeq : (loc' i == loc i)
    · simp [bne, hbeq] at hall
    · exact beq_iff_eq.mp hbeq
  have hCardEq : ((List.finRange K).filter (fun i => decide (loc' i ≠ loc i))).length =
      movedCount loc loc' := by
    unfold movedCount
    rw [countFin_eq_filter_finRange]
    exact congrArg List.length (congrArg (fun p => (List.finRange K).filter p)
      (funext fun i => by by_cases h : loc' i = loc i <;> simp [h]))
  exact ⟨hFunEq, hMovedEq, by rw [hCardEq, hMovedEq]⟩

/-- Carrier placement in `Mode 2` (`ExtraVacancyLatch`), distinguishing regular vessel berths from
    a transient exit latch slot. -/
inductive CarrierSlot (V : Nat) where
  | inBerth (v : Fin V) : CarrierSlot V
  | inLatch (v : Fin V) : CarrierSlot V
  deriving DecidableEq, Repr

def slotBerthCount {K V : Nat} (st : Fin K → CarrierSlot V) (v : Fin V) : Nat :=
  countFin (fun i => st i == .inBerth v)

def totalLatchCount {K V : Nat} (st : Fin K → CarrierSlot V) : Nat :=
  countFin (fun i => match st i with | .inBerth _ => false | .inLatch _ => true)

def slotMovedCount {K V : Nat} (st st' : Fin K → CarrierSlot V) : Nat :=
  countFin (fun i => st' i != st i)

def ringSuccVal (k u : Nat) : Nat :=
  if u + 1 = k then 0 else u + 1

theorem ringSuccVal_eq_mod {k u : Nat} (hk : 2 ≤ k) (hu : u < k) :
    ringSuccVal k u = (u + 1) % k ∧ ringSuccVal k u < k ∧ ringSuccVal k u ≠ u := by
  unfold ringSuccVal
  by_cases h : u + 1 = k
  · rw [ite_true_eq h, h, Nat.mod_self]
    exact ⟨rfl, by omega, by omega⟩
  · rw [ite_false_eq h]
    have hlt : u + 1 < k := by omega
    exact ⟨(Nat.mod_eq_of_lt hlt).symm, hlt, by omega⟩

/-- Explicit `(k + 1)`-step single-carrier trajectory resolving a saturated `k`-ring (`2 ≤ k`)
    using at most `1` transient latch slot across the entire world (`Mode 2` contrast). -/
def latchCycleTrajectory (k : Nat) (hk : 2 ≤ k) (t : Nat) (i : Fin k) : CarrierSlot k :=
  if t = 0 then
    .inBerth i
  else if t ≤ k then
    if i.val = 0 then
      .inLatch ⟨0, by omega⟩
    else if k + 1 - t ≤ i.val then
      .inBerth ⟨ringSuccVal k i.val, (ringSuccVal_eq_mod hk i.isLt).2.1⟩
    else
      .inBerth i
  else
    .inBerth ⟨ringSuccVal k i.val, (ringSuccVal_eq_mod hk i.isLt).2.1⟩

theorem countFin_le_one_of_unique :
    ∀ {n : Nat} (p : Fin n → Bool),
      (∀ i j : Fin n, p i = true → p j = true → i = j) → countFin p ≤ 1
  | 0, _, _ => Nat.zero_le 1
  | n + 1, p, huniq => by
    unfold countFin
    cases hp0 : p 0
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact countFin_le_one_of_unique (fun i : Fin n => p i.succ) (fun a b ha hb => by
        have heq := huniq a.succ b.succ ha hb
        exact Fin.ext (by have hv : a.val + 1 = b.val + 1 := congrArg Fin.val heq; omega))
    · simp only [↓reduceIte]
      have htail0 : countFin (fun i : Fin n => p i.succ) = 0 := by
        apply (countFin_eq_zero_iff _).mpr
        intro r
        cases hpr : p r.succ
        · rfl
        · exfalso
          have heq := huniq r.succ 0 hpr hp0
          have hv : r.val + 1 = 0 := congrArg Fin.val heq
          omega
      rw [htail0]
      exact Nat.le_refl 1

theorem latchCycleTrajectory_unchanged_except {k : Nat} (hk : 2 ≤ k)
    (t : Nat) (_ht : t < k + 1) (i : Fin k)
    (hNotMover : if t = 0 then i.val ≠ 0 else if t < k then i.val ≠ k - t else i.val ≠ 0) :
    latchCycleTrajectory k hk (t + 1) i = latchCycleTrajectory k hk t i := by
  unfold latchCycleTrajectory
  by_cases ht0 : t = 0
  · subst ht0
    simp only [↓reduceIte] at hNotMover
    rw [ite_false_eq (by decide : 1 ≠ 0), ite_true_eq (by omega : 1 ≤ k),
        ite_false_eq hNotMover, ite_false_eq (by have := i.isLt; omega : ¬ (k + 1 - 1 ≤ i.val)),
        ite_true_eq rfl]
  · rw [ite_false_eq ht0] at hNotMover
    by_cases htk : t < k
    · rw [ite_true_eq htk] at hNotMover
      rw [ite_false_eq (by omega : t + 1 ≠ 0), ite_true_eq (by omega : t + 1 ≤ k),
          ite_false_eq ht0, ite_true_eq (by omega : t ≤ k)]
      by_cases hi0 : i.val = 0
      · rw [ite_true_eq hi0, ite_true_eq hi0]
      · rw [ite_false_eq hi0, ite_false_eq hi0]
        by_cases hc1 : k + 1 - (t + 1) ≤ i.val
        · have hc2 : k + 1 - t ≤ i.val := by omega
          rw [ite_true_eq hc1, ite_true_eq hc2]
        · have hc2 : ¬ (k + 1 - t ≤ i.val) := by omega
          rw [ite_false_eq hc1, ite_false_eq hc2]
    · rw [ite_false_eq htk] at hNotMover
      have hteq : t = k := by omega
      subst t
      rw [ite_false_eq (by omega : k + 1 ≠ 0), ite_false_eq (by omega : ¬ (k + 1 ≤ k)),
          ite_false_eq (by omega : k ≠ 0), ite_true_eq (Nat.le_refl k),
          ite_false_eq hNotMover, ite_true_eq (by omega : k + 1 - k ≤ i.val)]

/-- **Theorem 1.1b (`Mode 2` Single-Latch Unlock Contrast, `∀ k ≥ 2`):**
    Adding even a single 1-slot transient latch (`totalLatchCount ≤ 1`) removes the saturated
    single-carrier impossibility: for every `k ≥ 2`, `latchCycleTrajectory k hk` transforms the
    saturated unit-capacity `k`-ring `i ↦ .inBerth i` (`totalLatchCount = 0`) into the shifted
    ring `i ↦ .inBerth ((i + 1) % k)` (`totalLatchCount = 0`) in `k + 1` steps such that:
    1. Every step `t → t + 1` (`t < k + 1`) changes **at most `1` carrier** (`slotMovedCount ≤ 1`);
    2. Every intermediate state (`0 ≤ t ≤ k + 1`) obeys `slotBerthCount ≤ 1` on every vessel and
       `totalLatchCount ≤ 1` globally (`≤ 1` transient seat);
    3. Every carrier advances to its distinct successor berth `(i + 1) % k ≠ i`. -/
theorem single_latch_unlocks_saturated_cycle_single_steps (k : Nat) (hk : 2 ≤ k) :
    (∀ i : Fin k, latchCycleTrajectory k hk 0 i = .inBerth i) ∧
    totalLatchCount (latchCycleTrajectory k hk 0) = 0 ∧
    (∀ i : Fin k, latchCycleTrajectory k hk (k + 1) i =
      .inBerth ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) ∧
    totalLatchCount (latchCycleTrajectory k hk (k + 1)) = 0 ∧
    (∀ i : Fin k, latchCycleTrajectory k hk (k + 1) i ≠ latchCycleTrajectory k hk 0 i) ∧
    (∀ t : Nat, t ≤ k + 1 →
      totalLatchCount (latchCycleTrajectory k hk t) ≤ 1 ∧
      ∀ v : Fin k, slotBerthCount (latchCycleTrajectory k hk t) v ≤ 1) ∧
    (∀ t : Nat, t < k + 1 →
      slotMovedCount (latchCycleTrajectory k hk t) (latchCycleTrajectory k hk (t + 1)) ≤ 1) := by
  have hInit : ∀ i : Fin k, latchCycleTrajectory k hk 0 i = .inBerth i := fun _ => rfl
  have hFinal : ∀ i : Fin k, latchCycleTrajectory k hk (k + 1) i =
      .inBerth ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
    intro i
    unfold latchCycleTrajectory
    rw [ite_false_eq (by omega : k + 1 ≠ 0), ite_false_eq (by omega : ¬ (k + 1 ≤ k))]
    exact congrArg CarrierSlot.inBerth (Fin.ext (ringSuccVal_eq_mod hk i.isLt).1)
  have hLat0 : totalLatchCount (latchCycleTrajectory k hk 0) = 0 :=
    (countFin_eq_zero_iff _).mpr (fun _ => rfl)
  have hLatEnd : totalLatchCount (latchCycleTrajectory k hk (k + 1)) = 0 := by
    apply (countFin_eq_zero_iff _).mpr
    intro i; rw [hFinal i]
  have hAllMoved : ∀ i : Fin k,
      latchCycleTrajectory k hk (k + 1) i ≠ latchCycleTrajectory k hk 0 i := by
    intro i heq
    rw [hFinal i, hInit i] at heq
    injection heq with hfin
    have hv := congrArg Fin.val hfin
    dsimp at hv
    have hne := (ringSuccVal_eq_mod hk i.isLt).2.2
    rw [(ringSuccVal_eq_mod hk i.isLt).1] at hne
    exact hne hv
  refine ⟨hInit, hLat0, hFinal, hLatEnd, hAllMoved, ?_, ?_⟩
  · intro t _
    refine ⟨?_, ?_⟩
    · apply countFin_le_one_of_unique
      intro i j hi hj
      by_cases ht0 : t = 0
      · subst ht0; simp [latchCycleTrajectory] at hi
      · by_cases htk : t ≤ k
        · dsimp [latchCycleTrajectory] at hi hj
          rw [ite_false_eq ht0, ite_true_eq htk] at hi hj
          by_cases hi0 : i.val = 0
          · by_cases hj0 : j.val = 0
            · exact Fin.ext (by omega)
            · rw [ite_false_eq hj0] at hj
              by_cases hcj : k + 1 - t ≤ j.val
              · rw [ite_true_eq hcj] at hj; cases hj
              · rw [ite_false_eq hcj] at hj; cases hj
          · rw [ite_false_eq hi0] at hi
            by_cases hci : k + 1 - t ≤ i.val
            · rw [ite_true_eq hci] at hi; cases hi
            · rw [ite_false_eq hci] at hi; cases hi
        · dsimp [latchCycleTrajectory] at hi
          rw [ite_false_eq ht0, ite_false_eq htk] at hi
          cases hi
    · intro v
      apply countFin_le_one_of_unique
      intro i j hi hj
      simp only [beq_iff_eq] at hi hj
      by_cases ht0 : t = 0
      · subst ht0
        dsimp [latchCycleTrajectory] at hi hj
        injection hi with hi'; injection hj with hj'
        exact hi'.trans hj'.symm
      · by_cases htk : t ≤ k
        · dsimp [latchCycleTrajectory] at hi hj
          rw [ite_false_eq ht0, ite_true_eq htk] at hi hj
          by_cases hi0 : i.val = 0
          · rw [ite_true_eq hi0] at hi; cases hi
          · by_cases hj0 : j.val = 0
            · rw [ite_true_eq hj0] at hj; cases hj
            · rw [ite_false_eq hi0] at hi; rw [ite_false_eq hj0] at hj
              have hiLt := i.isLt
              have hjLt := j.isLt
              by_cases hci : k + 1 - t ≤ i.val <;> by_cases hcj : k + 1 - t ≤ j.val
              · rw [ite_true_eq hci] at hi; rw [ite_true_eq hcj] at hj
                injection hi with hi'; injection hj with hj'
                have hv1 := congrArg Fin.val hi'
                have hv2 := congrArg Fin.val hj'
                dsimp [ringSuccVal] at hv1 hv2
                apply Fin.ext
                split at hv1 <;> split at hv2 <;> omega
              · rw [ite_true_eq hci] at hi; rw [ite_false_eq hcj] at hj
                injection hi with hi'; injection hj with hj'
                have hv1 := congrArg Fin.val hi'
                have hv2 := congrArg Fin.val hj'
                dsimp [ringSuccVal] at hv1
                apply Fin.ext
                split at hv1 <;> omega
              · rw [ite_false_eq hci] at hi; rw [ite_true_eq hcj] at hj
                injection hi with hi'; injection hj with hj'
                have hv1 := congrArg Fin.val hi'
                have hv2 := congrArg Fin.val hj'
                dsimp [ringSuccVal] at hv2
                apply Fin.ext
                split at hv2 <;> omega
              · rw [ite_false_eq hci] at hi; rw [ite_false_eq hcj] at hj
                injection hi with hi'; injection hj with hj'
                exact hi'.trans hj'.symm
        · dsimp [latchCycleTrajectory] at hi hj
          rw [ite_false_eq ht0, ite_false_eq htk] at hi hj
          injection hi with hi'; injection hj with hj'
          have hv1 := congrArg Fin.val hi'
          have hv2 := congrArg Fin.val hj'
          dsimp [ringSuccVal] at hv1 hv2
          have hiLt := i.isLt
          have hjLt := j.isLt
          apply Fin.ext
          split at hv1 <;> split at hv2 <;> omega
  · intro t ht
    apply countFin_le_one_of_unique
    intro i j hi hj
    simp only [bne_iff_ne] at hi hj
    by_cases ht0 : t = 0
    · have hiM : i.val = 0 := by
        by_cases hz : i.val = 0
        · exact hz
        · exfalso
          exact hi (latchCycleTrajectory_unchanged_except hk t ht i (by simp [ht0, hz]))
      have hjM : j.val = 0 := by
        by_cases hz : j.val = 0
        · exact hz
        · exfalso
          exact hj (latchCycleTrajectory_unchanged_except hk t ht j (by simp [ht0, hz]))
      exact Fin.ext (by omega)
    · by_cases htk : t < k
      · have hiM : i.val = k - t := by
          by_cases he : i.val = k - t
          · exact he
          · exfalso
            exact hi (latchCycleTrajectory_unchanged_except hk t ht i (by simp [ht0, htk, he]))
        have hjM : j.val = k - t := by
          by_cases he : j.val = k - t
          · exact he
          · exfalso
            exact hj (latchCycleTrajectory_unchanged_except hk t ht j (by simp [ht0, htk, he]))
        exact Fin.ext (by omega)
      · have hiM : i.val = 0 := by
          by_cases hz : i.val = 0
          · exact hz
          · exfalso
            exact hi (latchCycleTrajectory_unchanged_except hk t ht i (by simp [ht0, htk, hz]))
        have hjM : j.val = 0 := by
          by_cases hz : j.val = 0
          · exact hz
          · exfalso
            exact hj (latchCycleTrajectory_unchanged_except hk t ht j (by simp [ht0, htk, hz]))
        exact Fin.ext (by omega)

-- Helpers for Nodup lists over `Fin n` and cycle extraction on unit-capacity vessels:

def listPredCount {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + listPredCount p xs

theorem list_mem_split {α : Type} :
    ∀ {x : α} {ys : List α}, x ∈ ys → ∃ l₁ l₂ : List α, ys = l₁ ++ x :: l₂
  | _, y :: ys, hmem => by
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | htail
    · exact ⟨[], ys, rfl⟩
    · rcases list_mem_split htail with ⟨l₁, l₂, rfl⟩
      exact ⟨y :: l₁, l₂, rfl⟩

theorem exists_index_of_mem {α : Type} :
    ∀ {x : α} (xs : List α), x ∈ xs → ∃ (i : Nat) (hi : i < xs.length), xs[i]'hi = x
  | _, [], h => nomatch h
  | x, _ :: ys, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | htail
    · exact ⟨0, Nat.zero_lt_succ _, rfl⟩
    · rcases exists_index_of_mem ys htail with ⟨k, hk, hkx⟩
      exact ⟨k + 1, Nat.succ_lt_succ hk, hkx⟩

theorem nodup_getElem_inj {α : Type} :
    ∀ {xs : List α}, xs.Nodup →
      ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length),
        xs[i]'hi = xs[j]'hj → i = j
  | [], _, i, _, hi, _, _ => nomatch hi
  | a :: rest, hnd, 0, 0, _, _, _ => rfl
  | a :: rest, hnd, 0, j + 1, _, hj, heq => by
    exfalso
    rcases List.nodup_cons.mp hnd with ⟨ha, _⟩
    have hm : rest[j]'(Nat.lt_of_succ_lt_succ hj) ∈ rest :=
      List.getElem_mem (Nat.lt_of_succ_lt_succ hj)
    change a = rest[j]'(Nat.lt_of_succ_lt_succ hj) at heq
    rw [← heq] at hm
    exact ha hm
  | a :: rest, hnd, i + 1, 0, hi, _, heq => by
    exfalso
    rcases List.nodup_cons.mp hnd with ⟨ha, _⟩
    have hm : rest[i]'(Nat.lt_of_succ_lt_succ hi) ∈ rest :=
      List.getElem_mem (Nat.lt_of_succ_lt_succ hi)
    change rest[i]'(Nat.lt_of_succ_lt_succ hi) = a at heq
    rw [heq] at hm
    exact ha hm
  | _ :: rest, hnd, i + 1, j + 1, hi, hj, heq => by
    rcases List.nodup_cons.mp hnd with ⟨_, hrest⟩
    have hij := nodup_getElem_inj hrest i j
      (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq
    omega

theorem nodup_append_singleton {α : Type} {a : α} :
    ∀ (xs : List α), xs.Nodup → a ∉ xs → (xs ++ [a]).Nodup
  | [], _, _ => List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | b :: tail, hnd, ha => by
    rcases List.nodup_cons.mp hnd with ⟨hb, htail⟩
    have haTail : a ∉ tail := fun hm => ha (List.Mem.tail b hm)
    have hab : b ≠ a := fun he => ha (by subst he; exact List.Mem.head tail)
    rw [List.cons_append]
    refine List.nodup_cons.mpr ⟨?_, nodup_append_singleton tail htail haTail⟩
    intro hm
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    exact hm.elim hb hab

theorem nodup_reverse_of_nodup {α : Type} :
    ∀ (xs : List α), xs.Nodup → xs.reverse.Nodup
  | [], _ => List.nodup_nil
  | a :: rest, hnd => by
    rcases List.nodup_cons.mp hnd with ⟨ha, hrest⟩
    rw [List.reverse_cons]
    exact nodup_append_singleton rest.reverse (nodup_reverse_of_nodup rest hrest)
      (fun hm => ha (List.mem_reverse.mp hm))

theorem listPredCount_append {α : Type} (p : α → Bool) :
    ∀ (l₁ l₂ : List α), listPredCount p (l₁ ++ l₂) = listPredCount p l₁ + listPredCount p l₂
  | [], l₂ => by simp [listPredCount]
  | _ :: xs, l₂ => by
    dsimp [listPredCount]
    rw [listPredCount_append p xs l₂]; omega

theorem nodup_remove_middle {α : Type} {x : α} :
    ∀ (l₁ l₂ : List α), (l₁ ++ x :: l₂).Nodup → (x ∉ l₁ ∧ x ∉ l₂ ∧ (l₁ ++ l₂).Nodup)
  | [], l₂ => by
    intro h
    rw [List.nil_append] at h
    rcases List.nodup_cons.mp h with ⟨hx, hl₂⟩
    exact ⟨by simp, hx, hl₂⟩
  | y :: l₁, l₂ => by
    intro h
    rw [List.cons_append] at h
    rcases List.nodup_cons.mp h with ⟨hy, hrest⟩
    rcases nodup_remove_middle l₁ l₂ hrest with ⟨hx1, hx2, hnd⟩
    have hyx : y ≠ x := fun heq => hy (by subst heq; simp)
    refine ⟨?_, hx2, List.nodup_cons.mpr ⟨?_, hnd⟩⟩
    · intro hmem
      cases List.mem_cons.mp hmem with
      | inl h1 => exact hyx h1.symm
      | inr h1 => exact hx1 h1
    · intro hmem
      apply hy
      cases List.mem_append.mp hmem with
      | inl h1 => exact List.mem_append.mpr (Or.inl h1)
      | inr h1 => exact List.mem_append.mpr (Or.inr (List.Mem.tail x h1))

theorem nodup_subset_length_le {α : Type} :
    ∀ (xs ys : List α), xs.Nodup → ys.Nodup → (∀ a, a ∈ xs → a ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnx, hny, hsub => by
    rcases List.nodup_cons.mp hnx with ⟨hxNot, hnxTail⟩
    rcases list_mem_split (hsub x (List.Mem.head xs)) with ⟨l₁, l₂, rfl⟩
    rcases nodup_remove_middle l₁ l₂ hny with ⟨_, _, hnyRest⟩
    have hsubTail : ∀ a, a ∈ xs → a ∈ l₁ ++ l₂ := by
      intro a ha
      have hmem := hsub a (List.Mem.tail x ha)
      simp only [List.mem_append, List.mem_cons] at hmem ⊢
      rcases hmem with h1 | rfl | h2
      · exact Or.inl h1
      · exact absurd ha hxNot
      · exact Or.inr h2
    have ih := nodup_subset_length_le xs (l₁ ++ l₂) hnxTail hnyRest hsubTail
    simp only [List.length_append, List.length_cons] at ih ⊢
    omega

theorem nodup_map_of_injective {α β : Type} (f : α → β)
    (hInj : ∀ a b, f a = f b → a = b) :
    ∀ (xs : List α), xs.Nodup → (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: rest, hnd => by
    rcases List.nodup_cons.mp hnd with ⟨ha, hrest⟩
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_, nodup_map_of_injective f hInj rest hrest⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨b, hb, hab⟩
    exact ha (hInj b a hab ▸ hb)

theorem finRange_nodup_and_mem :
    ∀ (n : Nat), (List.finRange n).Nodup ∧ (∀ i : Fin n, i ∈ List.finRange n)
  | 0 => ⟨List.nodup_nil, fun i => Fin.elim0 i⟩
  | n + 1 => by
    rcases finRange_nodup_and_mem n with ⟨hnd, hmem⟩
    rw [List.finRange_succ]
    refine ⟨List.nodup_cons.mpr ⟨?_, ?_⟩, ?_⟩
    · intro hm
      rcases List.mem_map.mp hm with ⟨j, _, hj⟩
      have hv : j.val + 1 = 0 := congrArg Fin.val hj; omega
    · exact nodup_map_of_injective Fin.succ
        (fun a b hab => Fin.ext (by have hv : a.val + 1 = b.val + 1 := congrArg Fin.val hab; omega))
        (List.finRange n) hnd
    · intro i
      match i with
      | ⟨0, _⟩ => exact List.Mem.head _
      | ⟨k + 1, hk⟩ =>
        apply List.Mem.tail
        exact List.mem_map.mpr ⟨⟨k, Nat.lt_of_succ_lt_succ hk⟩, hmem _, rfl⟩

theorem nodup_fin_length_le {n : Nat} (xs : List (Fin n)) (hnd : xs.Nodup) :
    xs.length ≤ n := by
  rcases finRange_nodup_and_mem n with ⟨hndR, hmemR⟩
  have hle := nodup_subset_length_le xs (List.finRange n) hnd hndR (fun a _ => hmemR a)
  rw [List.length_finRange] at hle
  exact hle

def orbitPrefix {α : Type} (step : α → α) (s : α) : Nat → List α
  | 0 => []
  | m + 1 => orbitPrefix step s m ++ [advance step m s]

theorem orbitPrefix_length {α : Type} (step : α → α) (s : α) :
    ∀ m : Nat, (orbitPrefix step s m).length = m
  | 0 => rfl
  | m + 1 => by simp [orbitPrefix, orbitPrefix_length step s m]

theorem getElem_append_singleton_left {α : Type} :
    ∀ (xs : List α) (a : α) (i : Nat) (hi : i < xs.length) (hi' : i < (xs ++ [a]).length),
      (xs ++ [a])[i]'hi' = xs[i]'hi
  | [], _, _, hi, _ => nomatch hi
  | _ :: _, _, 0, _, _ => rfl
  | _ :: rest, a, i + 1, hi, hi' =>
    getElem_append_singleton_left rest a i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi')

theorem getElem_append_singleton_last {α : Type} :
    ∀ (xs : List α) (a : α) (hi : xs.length < (xs ++ [a]).length),
      (xs ++ [a])[xs.length]'hi = a
  | [], _, _ => rfl
  | _ :: rest, a, hi =>
    getElem_append_singleton_last rest a (Nat.lt_of_succ_lt_succ hi)

theorem not_nodup_exists_repeat {α : Type} :
    ∀ (xs : List α), (¬ xs.Nodup) →
      ∃ (a b : Nat) (ha : a < xs.length) (hb : b < xs.length),
        a < b ∧ xs[a]'ha = xs[b]'hb
  | [], h => absurd List.nodup_nil h
  | x :: xs, h => by
    by_cases hx : x ∈ xs
    · rcases exists_index_of_mem xs hx with ⟨j, hj, hjx⟩
      exact ⟨0, j + 1, Nat.zero_lt_succ _, Nat.succ_lt_succ hj, Nat.zero_lt_succ j, hjx.symm⟩
    · have hnotTail : ¬ xs.Nodup := fun hnd => h (List.nodup_cons.mpr ⟨hx, hnd⟩)
      rcases not_nodup_exists_repeat xs hnotTail with ⟨a, b, ha, hb, hab, heq⟩
      exact ⟨a + 1, b + 1, Nat.succ_lt_succ ha, Nat.succ_lt_succ hb,
        Nat.succ_lt_succ hab, heq⟩

theorem get_orbitPrefix {α : Type} (step : α → α) (s : α) :
    ∀ (m i : Nat) (hi : i < (orbitPrefix step s m).length),
      (orbitPrefix step s m)[i]'hi = advance step i s
  | 0, _, hi => nomatch hi
  | m + 1, i, hi => by
    have hlen := orbitPrefix_length step s m
    by_cases him : i < m
    · have him' : i < (orbitPrefix step s m).length := by omega
      change (orbitPrefix step s m ++ [advance step m s])[i]'hi = _
      rw [getElem_append_singleton_left _ _ i him' hi]
      exact get_orbitPrefix step s m i him'
    · have hieq : i = m := by simp [orbitPrefix, hlen] at hi; omega
      subst i
      change (orbitPrefix step s m ++ [advance step m s])[m]'hi = _
      have hLast := getElem_append_singleton_last (orbitPrefix step s m) (advance step m s)
        (by simp [hlen])
      have hCongr := getElem_congr_idx (orbitPrefix step s m ++ [advance step m s])
        hlen.symm hi (by simp [hlen])
      exact hCongr.trans hLast

theorem injective_fin_minimal_period {K : Nat} (step : Fin K → Fin K)
    (hInj : ∀ a b, step a = step b → a = b) (s : Fin K) :
    ∃ k : Nat, 1 ≤ k ∧ k ≤ K ∧
      advance step k s = s ∧
      (∀ a b : Nat, a < b → b < k → advance step a s ≠ advance step b s) := by
  have hNotNd : ¬ (orbitPrefix step s (K + 1)).Nodup := by
    intro hnd
    have hle := nodup_fin_length_le (orbitPrefix step s (K + 1)) hnd
    rw [orbitPrefix_length] at hle
    omega
  rcases not_nodup_exists_repeat _ hNotNd with ⟨a, b, ha, hb, hab, heq⟩
  rw [get_orbitPrefix step s (K + 1) a ha, get_orbitPrefix step s (K + 1) b hb] at heq
  have hbLe : b ≤ K := by rw [orbitPrefix_length] at hb; omega
  have hret0 : advance step (b - a) s = s := by
    apply recurrent_injective_returns_to_origin step hInj s a (b - a)
    have hsum : b - a + a = b := by omega
    rw [hsum]; exact heq.symm
  let W := b - a
  have hWpos : 1 ≤ W := by omega
  have hWle : W ≤ K := by omega
  have hMin : ∀ M : Nat, (∃ w, 1 ≤ w ∧ w ≤ M ∧ advance step w s = s) →
      ∃ k, 1 ≤ k ∧ k ≤ M ∧ advance step k s = s ∧ (∀ r, 1 ≤ r → r < k → advance step r s ≠ s) := by
    intro M
    induction M with
    | zero => rintro ⟨w, hw1, hw0, _⟩; omega
    | succ m ih =>
      rintro ⟨w, hw1, hwm, hwEq⟩
      by_cases hex : ∃ w', 1 ≤ w' ∧ w' ≤ m ∧ advance step w' s = s
      · rcases ih hex with ⟨k, hk1, hkm, hkEq, hkMin⟩
        exact ⟨k, hk1, by omega, hkEq, hkMin⟩
      · have hweq : w = m + 1 := by
          by_cases hwm' : w ≤ m
          · exfalso; exact hex ⟨w, hw1, hwm', hwEq⟩
          · omega
        subst hweq
        refine ⟨m + 1, hw1, Nat.le_refl _, hwEq, ?_⟩
        intro r hr1 hrl hrEq
        exact hex ⟨r, hr1, by omega, hrEq⟩
  rcases hMin W ⟨W, hWpos, Nat.le_refl W, hret0⟩ with ⟨k, hk1, hkW, hkRet, hkMin⟩
  refine ⟨k, hk1, by omega, hkRet, ?_⟩
  intro x y hxy hyk hxyEq
  have hsubRet : advance step (y - x) s = s := by
    apply recurrent_injective_returns_to_origin step hInj s x (y - x)
    have hsum : y - x + x = y := by omega
    rw [hsum]; exact hxyEq.symm
  exact hkMin (y - x) (by omega) (by omega) hsubRet

theorem sumNatFin_const_one : ∀ n : Nat, sumNatFin (fun _ : Fin n => 1) = n
  | 0 => rfl
  | m + 1 => by
    unfold sumNatFin
    dsimp only
    rw [sumNatFin_const_one m]
    omega

theorem unit_countAt_injective_surjective {K V : Nat} (f : Fin K → Fin V)
    (hUnit : ∀ v : Fin V, countAt f v = 1) :
    (∀ i j : Fin K, f i = f j → i = j) ∧
    (∀ v : Fin V, ∃ i : Fin K, f i = v) ∧
    K = V := by
  have hInj : ∀ i j : Fin K, f i = f j → i = j := by
    intro i j hij
    by_cases hne : i = j
    · exact hne
    · exfalso
      have hge2 := countFin_ge_two_of_two (fun r => f r == f i) i j hne
        (by simp) (by simp [hij])
      have hu := hUnit (f i)
      unfold countAt at hu
      omega
  have hSurj : ∀ v : Fin V, ∃ i : Fin K, f i = v := by
    intro v
    have hpos : 0 < countAt f v := by rw [hUnit v]; decide
    rcases findFin (fun i => f i == v) hpos with ⟨i, hi⟩
    exact ⟨i, beq_iff_eq.mp hi⟩
  have hKV : K = V := by
    have hs := sumNatFin_countAt f
    have h1 : (fun v : Fin V => countAt f v) = (fun _ => 1) := funext hUnit
    rw [h1, sumNatFin_const_one V] at hs
    exact hs.symm
  exact ⟨hInj, hSurj, hKV⟩

/-- **Theorem 1.2a (`Mode 4` Flow Conservation Equivalence and Cycle Necessity at `cap = 1`):**
    On any saturated vessel system (`∀ v, countAt loc v = cap v`):
    1. Capacity preservation `∀ v, countAt loc' v ≤ cap v` (equivalently `= cap v`) holds
       **if and only if** every vessel satisfies exact flow balance `inCount loc loc' v = outCount loc loc' v`;
    2. Every nontrivial balanced transition `loc' ≠ loc` involves at least two distinct vessels
       `u ≠ w` with strictly positive inflow and outflow (`1 ≤ inCount` and `1 ≤ outCount`);
    3. When `∀ v, cap v = 1`, `K = V` and every nontrivial valid transition `loc' ≠ loc` induces a
       bijection `perm : Fin K → Fin K` (`loc (perm i) = loc' i`) such that **every** moved carrier
       `i` (`loc' i ≠ loc i`, with at least one such `i`) traverses a simple closed cycle of length
       `k` with **`2 ≤ k ≤ K`** visiting `k` pairwise distinct carriers and vessels. -/
theorem saturated_transition_zero_flow_balance_and_unit_cycles {K V : Nat}
    (cap : Fin V → Nat) (loc loc' : Fin K → Fin V)
    (hSat : ∀ v, countAt loc v = cap v) :
    ((∀ v, countAt loc' v ≤ cap v) ↔ (∀ v, countAt loc' v = cap v)) ∧
    ((∀ v, countAt loc' v = cap v) ↔ (∀ v, inCount loc loc' v = outCount loc loc' v)) ∧
    (loc' ≠ loc → (∀ v, countAt loc' v = cap v) →
      ∃ u w : Fin V, u ≠ w ∧
        1 ≤ inCount loc loc' u ∧ 1 ≤ outCount loc loc' u ∧
        1 ≤ inCount loc loc' w ∧ 1 ≤ outCount loc loc' w) ∧
    ((∀ v, cap v = 1) → loc' ≠ loc → (∀ v, countAt loc' v ≤ cap v) →
      K = V ∧
      ∃ perm : Fin K → Fin K,
        (∀ i, loc (perm i) = loc' i) ∧
        (∀ a b, perm a = perm b → a = b) ∧
        (∃ i₀, loc' i₀ ≠ loc i₀) ∧
        (∀ i : Fin K, loc' i ≠ loc i →
          ∃ k : Nat, 2 ≤ k ∧ k ≤ K ∧
            advance perm k i = i ∧
            (∀ a b : Nat, a < b → b < k →
              advance perm a i ≠ advance perm b i ∧
              loc (advance perm a i) ≠ loc (advance perm b i)))) := by
  have hLeIffEq : (∀ v, countAt loc' v ≤ cap v) ↔ (∀ v, countAt loc' v = cap v) :=
    ⟨saturated_le_cap_forces_eq_cap cap loc loc' hSat, fun h v => Nat.le_of_eq (h v)⟩
  have hEqIffFlow : (∀ v, countAt loc' v = cap v) ↔
      (∀ v, inCount loc loc' v = outCount loc loc' v) := by
    constructor
    · intro hEq v
      have hBal := countAt_flow_balance loc loc' v
      have hs := hSat v
      have he := hEq v
      omega
    · intro hFlow v
      have hBal := countAt_flow_balance loc loc' v
      have hs := hSat v
      have hf := hFlow v
      have hOutLe : outCount loc loc' v ≤ countAt loc v := by
        have := countAt_eq_stay_add_out loc loc' v; omega
      omega
  have hExistsMovedOfNe : loc' ≠ loc → 0 < movedCount loc loc' := by
    intro hNe
    cases hm : movedCount loc loc' with
    | zero =>
      exfalso
      apply hNe
      funext i
      have hi := (countFin_eq_zero_iff _).mp hm i
      cases hb : (loc' i == loc i)
      · simp [bne, hb] at hi
      · exact beq_iff_eq.mp hb
    | succ m => omega
  refine ⟨hLeIffEq, hEqIffFlow, ?_, ?_⟩
  · intro hNe hEqCap
    rcases findFin (fun i => loc' i != loc i) (hExistsMovedOfNe hNe) with ⟨i₀, hi₀⟩
    have hne₀ : loc' i₀ ≠ loc i₀ := fun he => by simp [he, bne] at hi₀
    let u := loc i₀
    let w := loc' i₀
    have huw : u ≠ w := Ne.symm hne₀
    have hOutU : 1 ≤ outCount loc loc' u := by
      apply countFin_pos_of_true _ i₀
      have h2 : (loc' i₀ != u) = true := bne_iff_ne.mpr hne₀
      simp [u, h2]
    have hInW : 1 ≤ inCount loc loc' w := by
      apply countFin_pos_of_true _ i₀
      have h1 : (loc i₀ != w) = true := bne_iff_ne.mpr (Ne.symm hne₀)
      simp [w, h1]
    have hFlow := hEqIffFlow.mp hEqCap
    exact ⟨u, w, huw, by rw [hFlow u]; exact hOutU, hOutU, hInW, by rw [← hFlow w]; exact hInW⟩
  · intro hCap1 hNe hLeCap
    have hEqCap := hLeIffEq.mp hLeCap
    have hUnitLoc : ∀ v, countAt loc v = 1 := fun v => (hSat v).trans (hCap1 v)
    have hUnitLoc' : ∀ v, countAt loc' v = 1 := fun v => (hEqCap v).trans (hCap1 v)
    rcases unit_countAt_injective_surjective loc hUnitLoc with ⟨hInjLoc, _, hKV⟩
    rcases unit_countAt_injective_surjective loc' hUnitLoc' with ⟨hInjLoc', _, _⟩
    let carrierAt : Fin V → Fin K := fun v =>
      (findFin (fun j => loc j == v) (by rw [← countAt, hUnitLoc v]; decide)).1
    have hLocCarrier : ∀ v : Fin V, loc (carrierAt v) = v := fun v =>
      beq_iff_eq.mp (findFin (fun j => loc j == v) (by rw [← countAt, hUnitLoc v]; decide)).2
    let perm : Fin K → Fin K := fun i => carrierAt (loc' i)
    have hPermSpec : ∀ i, loc (perm i) = loc' i := fun i => hLocCarrier (loc' i)
    have hPermInj : ∀ a b, perm a = perm b → a = b := by
      intro a b hab
      apply hInjLoc'
      rw [← hPermSpec a, ← hPermSpec b, hab]
    rcases findFin (fun i => loc' i != loc i) (hExistsMovedOfNe hNe) with ⟨i₀, hi₀⟩
    have hi₀Ne : loc' i₀ ≠ loc i₀ := fun he => by simp [he, bne] at hi₀
    refine ⟨hKV, perm, hPermSpec, hPermInj, ⟨i₀, hi₀Ne⟩, ?_⟩
    intro i hiMove
    rcases injective_fin_minimal_period perm hPermInj i with ⟨k, hk1, hkK, hkRet, hkDist⟩
    have hkNe1 : k ≠ 1 := by
      intro hkEq1
      subst hkEq1
      change perm i = i at hkRet
      have := congrArg loc hkRet
      rw [hPermSpec i] at this
      exact hiMove this
    refine ⟨k, by omega, hkK, hkRet, ?_⟩
    intro a b hab hbk
    have hne := hkDist a b hab hbk
    exact ⟨hne, fun hveq => hne (hInjLoc _ _ hveq)⟩

-- Berth-level mutual locks (`in-degree ≤ 1`, `out-degree ≤ 1`), disjoint closed cycles,
-- and rotation-invariant leaderless `cycleShift`:

/-- Symmetric berth-level lock invariant (`in-degree ≤ 1` and `out-degree ≤ 1`):
    `lockedSucc a = some b ↔ lockedPred b = some a`. -/
def MutualLock {B : Nat} (lockedSucc lockedPred : Fin B → Option (Fin B)) : Prop :=
  ∀ a b : Fin B, lockedSucc a = some b ↔ lockedPred b = some a

theorem lockedSucc_injective_of_mutual {B : Nat}
    {lockedSucc lockedPred : Fin B → Option (Fin B)}
    (hMut : MutualLock lockedSucc lockedPred)
    {a₁ a₂ b : Fin B} (h1 : lockedSucc a₁ = some b) (h2 : lockedSucc a₂ = some b) :
    a₁ = a₂ := by
  have hp1 := (hMut a₁ b).mp h1
  have hp2 := (hMut a₂ b).mp h2
  rw [hp1] at hp2
  injection hp2

/-- Simple closed locked chain `cyc = [b₀, b₁, ..., b_{k-1}]` (`k ≥ 2`). -/
def IsLockedSimpleCycle {B : Nat} (lockedSucc : Fin B → Option (Fin B))
    (cyc : List (Fin B)) : Prop :=
  2 ≤ cyc.length ∧
  cyc.Nodup ∧
  ∀ (i : Nat) (hi : i < cyc.length),
    lockedSucc (cyc[i]'hi) =
      some (cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)))

def rotateOne {α : Type} : List α → List α
  | [] => []
  | a :: rest => rest ++ [a]

def rotateList {α : Type} (r : Nat) (xs : List α) : List α :=
  advance rotateOne r xs

theorem rotateOne_length {α : Type} : ∀ xs : List α, (rotateOne xs).length = xs.length
  | [] => rfl
  | a :: rest => by simp [rotateOne]

theorem rotateList_length {α : Type} :
    ∀ (r : Nat) (xs : List α), (rotateList r xs).length = xs.length
  | 0, xs => rfl
  | r + 1, xs => by
    unfold rotateList
    rw [advance_succ]
    change (rotateOne (rotateList r xs)).length = xs.length
    rw [rotateOne_length, rotateList_length r xs]

theorem mem_rotateOne_iff {α : Type} (x : α) :
    ∀ xs : List α, x ∈ rotateOne xs ↔ x ∈ xs
  | [] => Iff.rfl
  | a :: rest => by
    simp only [rotateOne, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun h => h.elim Or.inr Or.inl, fun h => h.elim Or.inr Or.inl⟩

theorem mem_rotateList_iff {α : Type} (x : α) :
    ∀ (r : Nat) (xs : List α), x ∈ rotateList r xs ↔ x ∈ xs
  | 0, _ => Iff.rfl
  | r + 1, xs => by
    unfold rotateList
    rw [advance_succ]
    exact (mem_rotateOne_iff x (rotateList r xs)).trans (mem_rotateList_iff x r xs)

theorem rotateOne_nodup {α : Type} : ∀ xs : List α, xs.Nodup → (rotateOne xs).Nodup
  | [], h => h
  | a :: rest, h => by
    rcases List.nodup_cons.mp h with ⟨ha, hrest⟩
    exact nodup_append_singleton rest hrest ha

theorem rotateList_nodup {α : Type} :
    ∀ (r : Nat) (xs : List α), xs.Nodup → (rotateList r xs).Nodup
  | 0, _, h => h
  | r + 1, xs, h => by
    unfold rotateList
    rw [advance_succ]
    exact rotateOne_nodup (rotateList r xs) (rotateList_nodup r xs h)

theorem getElem_rotateOne {α : Type} (xs : List α) :
    ∀ (i : Nat) (hi : i < (rotateOne xs).length),
      (rotateOne xs)[i]'hi =
        xs[(i + 1) % xs.length]'(Nat.mod_lt _ (by rw [rotateOne_length] at hi; omega)) := by
  cases xs with
  | nil => intro _ hi; nomatch hi
  | cons a rest =>
    intro i hi
    by_cases hir : i < rest.length
    · change (rest ++ [a])[i]'hi = _
      rw [getElem_append_singleton_left rest a i hir hi]
      have hlt : i + 1 < rest.length + 1 := by omega
      have hmod : (i + 1) % (a :: rest).length = i + 1 := Nat.mod_eq_of_lt hlt
      have hCongr := getElem_congr_idx (a :: rest) hmod
        (Nat.mod_lt _ (by simp)) hlt
      exact hCongr.symm
    · have hieq : i = rest.length := by simp [rotateOne] at hi; omega
      subst i
      change (rest ++ [a])[rest.length]'hi = _
      rw [getElem_append_singleton_last rest a hi]
      have hmod : (rest.length + 1) % (a :: rest).length = 0 := Nat.mod_self _
      have hCongr := getElem_congr_idx (a :: rest) hmod
        (Nat.mod_lt _ (by simp)) (Nat.zero_lt_succ rest.length)
      exact hCongr.symm

theorem getElem_rotateList {α : Type} :
    ∀ (r : Nat) (xs : List α) (i : Nat) (hi : i < (rotateList r xs).length),
      (rotateList r xs)[i]'hi =
        xs[(i + r) % xs.length]'(Nat.mod_lt _ (by rw [rotateList_length] at hi; omega))
  | 0, xs, i, hi => by
    have hlt : i < xs.length := hi
    have hmod : (i + 0) % xs.length = i := by simp [Nat.mod_eq_of_lt hlt]
    exact (getElem_congr_idx xs hmod (Nat.mod_lt _ (by omega)) hlt).symm
  | r + 1, xs, i, hi => by
    have hlenR := rotateList_length r xs
    have hpos : 0 < xs.length := by rw [rotateList_length] at hi; omega
    have hStepEq : rotateList (r + 1) xs = rotateOne (rotateList r xs) :=
      advance_succ rotateOne r xs
    have hiRot : i < (rotateOne (rotateList r xs)).length := by rw [← hStepEq]; exact hi
    have h1 : (rotateList (r + 1) xs)[i]'hi = (rotateOne (rotateList r xs))[i]'hiRot := by
      cases hStepEq; rfl
    rw [h1, getElem_rotateOne (rotateList r xs) i hiRot, getElem_rotateList r xs]
    apply getElem_congr_idx xs
    rw [hlenR]
    calc
      ((i + 1) % xs.length + r) % xs.length
          = ((i + 1) % xs.length + r % xs.length) % xs.length := by
            rw [Nat.add_mod ((i + 1) % xs.length) r, Nat.mod_mod]
      _ = (i + 1 + r) % xs.length := by rw [← Nat.add_mod]
      _ = (i + (r + 1)) % xs.length := by congr 1; omega

/-- Cyclic shift along a closed list `cyc`: maps each `cyc[i]` to `cyc[(i + 1) % cyc.length]`
    and leaves all elements outside `cyc` fixed. -/
def nextInCycle {α : Type} [DecidableEq α] (cyc : List α) : List α → α → α
  | [], x => x
  | [last], x => if x = last then cyc.headD x else x
  | a :: b :: rest, x => if x = a then b else nextInCycle cyc (b :: rest) x

def cycleShift {α : Type} [DecidableEq α] (cyc : List α) (x : α) : α :=
  nextInCycle cyc cyc x

theorem nextInCycle_not_mem {α : Type} [DecidableEq α] (cyc : List α) :
    ∀ (sub : List α) (x : α), x ∉ sub → nextInCycle cyc sub x = x
  | [], x, _ => rfl
  | [last], x, hnot => by
    have hne : x ≠ last := fun he => hnot (by subst he; exact List.Mem.head [])
    simp [nextInCycle, hne]
  | a :: b :: rest, x, hnot => by
    have hxa : x ≠ a := fun he => hnot (by subst he; exact List.Mem.head _)
    have htail : x ∉ b :: rest := fun hm => hnot (List.Mem.tail a hm)
    simp [nextInCycle, hxa, nextInCycle_not_mem cyc (b :: rest) x htail]

theorem nextInCycle_cons_eq {α : Type} [DecidableEq α] (c : List α) (a b : α) (tail : List α) :
    nextInCycle c (a :: b :: tail) a = b := by
  dsimp [nextInCycle]
  exact ite_true_eq rfl b _

theorem nextInCycle_cons_ne {α : Type} [DecidableEq α] (c : List α) (a b : α)
    (tail : List α) (x : α) (h : x ≠ a) :
    nextInCycle c (a :: b :: tail) x = nextInCycle c (b :: tail) x := by
  dsimp [nextInCycle]
  exact ite_false_eq h b _

theorem nextInCycle_append_rot {α : Type} [DecidableEq α] (a b : α) :
    ∀ (tail : List α) (x : α),
      (a :: b :: tail).Nodup →
      nextInCycle (b :: tail ++ [a]) (b :: tail ++ [a]) x =
        nextInCycle (a :: b :: tail) (a :: b :: tail) x := by
  intro tail x hnd
  rcases List.nodup_cons.mp hnd with ⟨haNot, _⟩
  by_cases hxa : x = a
  · subst x
    rw [nextInCycle_cons_eq]
    have hHead : (b :: tail ++ [a]).headD a = b := rfl
    suffices ∀ (u : α) (us : List α), a ∉ u :: us →
        nextInCycle (b :: tail ++ [a]) (u :: us ++ [a]) a = (b :: tail ++ [a]).headD a by
      exact (this b tail haNot).trans hHead
    intro u us
    induction us generalizing u with
    | nil =>
      intro hxNot
      have hxu : a ≠ u := fun he => hxNot (by subst he; exact List.Mem.head [])
      change (if a = u then a else if a = a then (b :: tail ++ [a]).headD a else a) = _
      rw [ite_false_eq hxu, ite_true_eq rfl]
    | cons w ws ih =>
      intro hxNot
      have hxu : a ≠ u := fun he => hxNot (by subst he; exact List.Mem.head _)
      have hxRest : a ∉ w :: ws := fun hm => hxNot (List.Mem.tail u hm)
      change (if a = u then w else nextInCycle (b :: tail ++ [a]) (w :: ws ++ [a]) a) = _
      rw [ite_false_eq hxu, ih w hxRest]
  · rw [nextInCycle_cons_ne (a :: b :: tail) a b tail x hxa]
    suffices ∀ (u : α) (us : List α),
        nextInCycle (b :: tail ++ [a]) (u :: us ++ [a]) x =
          nextInCycle (a :: b :: tail) (u :: us) x by
      exact this b tail
    intro u us
    induction us generalizing u with
    | nil =>
      change (if x = u then a else if x = a then (b :: tail ++ [a]).headD x else x) =
             (if x = u then (a :: b :: tail).headD x else x)
      by_cases hxu : x = u
      · rw [ite_true_eq hxu, ite_true_eq hxu]; rfl
      · rw [ite_false_eq hxu, ite_false_eq hxa, ite_false_eq hxu]
    | cons w ws ih =>
      change (if x = u then w else nextInCycle (b :: tail ++ [a]) (w :: ws ++ [a]) x) =
             (if x = u then w else nextInCycle (a :: b :: tail) (w :: ws) x)
      by_cases hxu : x = u
      · rw [ite_true_eq hxu, ite_true_eq hxu]
      · rw [ite_false_eq hxu, ite_false_eq hxu, ih w]

theorem cycleShift_rotateOne_eq {α : Type} [DecidableEq α] :
    ∀ (cyc : List α), cyc.Nodup → cycleShift (rotateOne cyc) = cycleShift cyc
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: tail, hnd => by
    funext x
    exact nextInCycle_append_rot a b tail x hnd

theorem cycleShift_rotateList_eq {α : Type} [DecidableEq α] :
    ∀ (r : Nat) (cyc : List α), cyc.Nodup → cycleShift (rotateList r cyc) = cycleShift cyc
  | 0, _, _ => rfl
  | r + 1, cyc, hnd => by
    unfold rotateList
    rw [advance_succ]
    change cycleShift (rotateOne (rotateList r cyc)) = cycleShift cyc
    rw [cycleShift_rotateOne_eq (rotateList r cyc) (rotateList_nodup r cyc hnd),
        cycleShift_rotateList_eq r cyc hnd]

theorem cycleShift_getElem {α : Type} [DecidableEq α] (cyc : List α) (hnd : cyc.Nodup) :
    ∀ (i : Nat) (hi : i < cyc.length),
      cycleShift cyc (cyc[i]'hi) =
        cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) := by
  intro i hi
  have hrotEq := congrFun (cycleShift_rotateList_eq i cyc hnd) (cyc[i]'hi)
  rw [← hrotEq]
  have hrlen : (rotateList i cyc).length = cyc.length := rotateList_length i cyc
  have h0lt : 0 < (rotateList i cyc).length := by omega
  have hhead : (rotateList i cyc)[0]'h0lt = cyc[i]'hi := by
    rw [getElem_rotateList i cyc 0 h0lt]
    have hmod : (0 + i) % cyc.length = i := by
      rw [Nat.zero_add]; exact Nat.mod_eq_of_lt hi
    exact getElem_congr_idx cyc hmod _ hi
  have h1Eq : ∀ (b : α) (a : α) (tail : List α)
      (hrc : rotateList i cyc = a :: b :: tail),
      b = cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) := by
    intro b a tail hrc
    have h1lt : 1 < (rotateList i cyc).length := by rw [hrc]; simp
    have hget1 := getElem_rotateList i cyc 1 h1lt
    rw [getElem1_of_eq_cons2 hrc h1lt] at hget1
    exact hget1.trans (getElem_congr_idx cyc (by rw [Nat.add_comm 1 i]) _ _)
  generalize hrc : rotateList i cyc = rcyc at hrlen h0lt hhead
  cases rcyc with
  | nil => simp at hrlen; omega
  | cons a rest =>
    have ha : a = cyc[i]'hi := hhead
    cases rest with
    | nil =>
      have hlen1 : cyc.length = 1 := hrlen.symm
      have hi0 : i = 0 := by omega
      subst i
      have hmod0 : (0 + 1) % cyc.length = 0 := by rw [hlen1]
      rw [← ha]
      dsimp [cycleShift, nextInCycle]
      rw [ite_true_eq rfl, ha]
      exact (getElem_congr_idx cyc hmod0 _ hi).symm
    | cons b tail =>
      have hb := h1Eq b a tail hrc
      rw [← ha]
      dsimp [cycleShift, nextInCycle]
      rw [ite_true_eq rfl]
      exact hb

theorem cycleShift_not_mem {α : Type} [DecidableEq α] (cyc : List α) (x : α) (hnot : x ∉ cyc) :
    cycleShift cyc x = x :=
  nextInCycle_not_mem cyc cyc x hnot

theorem cycleShift_reverse_cancel {α : Type} [DecidableEq α] (cyc : List α) (hnd : cyc.Nodup) :
    ∀ x : α, cycleShift cyc.reverse (cycleShift cyc x) = x := by
  have hndRev : cyc.reverse.Nodup := nodup_reverse_of_nodup cyc hnd
  intro x
  by_cases hx : x ∈ cyc
  · rcases exists_index_of_mem cyc hx with ⟨i, hi, hix⟩
    subst hix
    rw [cycleShift_getElem cyc hnd i hi]
    let n := cyc.length
    have hnPos : 0 < n := Nat.zero_lt_of_lt hi
    let j := (i + 1) % n
    have hjLt : j < n := Nat.mod_lt _ hnPos
    have hrIdxLt : n - 1 - j < cyc.reverse.length := by rw [List.length_reverse]; omega
    have hrevJ : cyc.reverse[n - 1 - j]'hrIdxLt = cyc[j]'hjLt := by
      rw [List.getElem_reverse]
      exact getElem_congr_idx cyc (by omega) _ hjLt
    rw [← hrevJ, cycleShift_getElem cyc.reverse hndRev (n - 1 - j) hrIdxLt]
    rw [List.getElem_reverse]
    apply getElem_congr_idx cyc _ _ hi
    simp only [List.length_reverse]
    change n - 1 - (n - 1 - j + 1) % n = i
    by_cases hij : i + 1 = n
    · have hj0 : j = 0 := by dsimp [j]; rw [hij, Nat.mod_self]
      have hmod : (n - 1 - 0 + 1) % n = 0 := by
        have h1 : n - 1 - 0 + 1 = n := by omega
        rw [h1, Nat.mod_self]
      rw [hj0, hmod]; omega
    · have hjEq : j = i + 1 := Nat.mod_eq_of_lt (by omega)
      have hlt : n - 1 - (i + 1) + 1 < n := by omega
      have hmod : (n - 1 - (i + 1) + 1) % n = n - 1 - i := by
        rw [Nat.mod_eq_of_lt hlt]; omega
      rw [hjEq, hmod]; omega
  · have hxRev : x ∉ cyc.reverse := fun hm => hx (List.mem_reverse.mp hm)
    rw [cycleShift_not_mem cyc x hx, cycleShift_not_mem cyc.reverse x hxRev]

theorem lockedCycle_iter_getElem {B : Nat} {lockedSucc : Fin B → Option (Fin B)}
    {cyc : List (Fin B)} (hCyc : IsLockedSimpleCycle lockedSucc cyc) :
    ∀ (i : Nat) (hi : i < cyc.length) (t : Nat),
      advance (fun b => (lockedSucc b).getD b) t (cyc[i]'hi) =
        cyc[(i + t) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))
  | i, hi, 0 => by
    have hmod : (i + 0) % cyc.length = i := by
      rw [Nat.add_zero]; exact Nat.mod_eq_of_lt hi
    exact (getElem_congr_idx cyc hmod _ hi).symm
  | i, hi, t + 1 => by
    have hpos : 0 < cyc.length := Nat.zero_lt_of_lt hi
    have hstep := hCyc.2.2 ((i + t) % cyc.length) (Nat.mod_lt _ hpos)
    rw [advance_succ, lockedCycle_iter_getElem hCyc i hi t]
    change ((lockedSucc (cyc[(i + t) % cyc.length]'_)).getD _) = _
    rw [hstep]
    dsimp only [Option.getD]
    apply getElem_congr_idx cyc
    have h1lt : 1 < cyc.length := by have := hCyc.1; omega
    rw [mod_add_one_mod (i + t) cyc.length h1lt]
    exact congrArg (· % cyc.length) (by omega)

/-- **Theorem 1.2b (`Mode 4` Disjoint Locked Cycles and Leaderless Rotation-Invariant Shift):**
    For any finite berth set `Fin B` with mutually consistent locks
    `MutualLock lockedSucc lockedPred` (`lockedSucc a = some b ↔ lockedPred b = some a`):
    1. Both outgoing and incoming lock degrees are `≤ 1` (`lockedSucc` and `lockedPred` are
       injective on `some`);
    2. Two simple closed locked chains `c₁, c₂` share a berth `b ∈ c₁ ∧ b ∈ c₂` **if and only if**
       `c₂` is a cyclic rotation `rotateList r c₁` (`r < c₁.length`); consequently, any two
       distinct cycles (`∀ r, rotateList r c₁ ≠ c₂`) are **completely berth-disjoint**
       (`∀ b, b ∈ c₁ → b ∉ c₂`, zero overlapping-wait conflict);
    3. Rotating `c₁` by any offset `r : Nat` preserves `IsLockedSimpleCycle` and induces the
       **identical** global shift function `cycleShift (rotateList r c₁) = cycleShift c₁` on all
       `Fin B` (with inverse `cycleShift c₁.reverse` — zero leader election needed!). -/
theorem mutual_lock_cycle_disjointness_and_leaderless_shift {B : Nat}
    (lockedSucc lockedPred : Fin B → Option (Fin B))
    (hMut : MutualLock lockedSucc lockedPred)
    (c₁ c₂ : List (Fin B))
    (hc₁ : IsLockedSimpleCycle lockedSucc c₁)
    (hc₂ : IsLockedSimpleCycle lockedSucc c₂) :
    (∀ a₁ a₂ b, lockedSucc a₁ = some b → lockedSucc a₂ = some b → a₁ = a₂) ∧
    (∀ b₁ b₂ a, lockedPred b₁ = some a → lockedPred b₂ = some a → b₁ = b₂) ∧
    ((∃ b : Fin B, b ∈ c₁ ∧ b ∈ c₂) ↔ (∃ r : Nat, r < c₁.length ∧ rotateList r c₁ = c₂)) ∧
    ((∀ r : Nat, rotateList r c₁ ≠ c₂) → ∀ b : Fin B, b ∈ c₁ → b ∉ c₂) ∧
    (∀ r : Nat,
      IsLockedSimpleCycle lockedSucc (rotateList r c₁) ∧
      cycleShift (rotateList r c₁) = cycleShift c₁) ∧
    (∀ x : Fin B, cycleShift c₁.reverse (cycleShift c₁ x) = x) := by
  have hInjSucc : ∀ a₁ a₂ b, lockedSucc a₁ = some b → lockedSucc a₂ = some b → a₁ = a₂ :=
    fun _ _ _ h1 h2 => lockedSucc_injective_of_mutual hMut h1 h2
  have hMutSymm : MutualLock lockedPred lockedSucc := fun b a => (hMut a b).symm
  have hInjPred : ∀ b₁ b₂ a, lockedPred b₁ = some a → lockedPred b₂ = some a → b₁ = b₂ :=
    fun _ _ _ h1 h2 => lockedSucc_injective_of_mutual hMutSymm h1 h2
  have hShareIffRot : (∃ b : Fin B, b ∈ c₁ ∧ b ∈ c₂) ↔
      (∃ r : Nat, r < c₁.length ∧ rotateList r c₁ = c₂) := by
    constructor
    · rintro ⟨b, hb1, hb2⟩
      rcases exists_index_of_mem c₁ hb1 with ⟨i₁, hi₁Lt, hi₁⟩
      rcases exists_index_of_mem c₂ hb2 with ⟨i₂, hi₂Lt, hi₂⟩
      let n₁ := c₁.length
      let n₂ := c₂.length
      have hn₁ : 2 ≤ n₁ := hc₁.1
      have hn₂ : 2 ≤ n₂ := hc₂.1
      have hOrbEq : ∀ t : Nat,
          c₁[(i₁ + t) % n₁]'(Nat.mod_lt _ (by omega)) =
            c₂[(i₂ + t) % n₂]'(Nat.mod_lt _ (by omega)) := by
        intro t
        have h1 := lockedCycle_iter_getElem hc₁ i₁ hi₁Lt t
        have h2 := lockedCycle_iter_getElem hc₂ i₂ hi₂Lt t
        rw [hi₁] at h1
        rw [hi₂] at h2
        exact h1.symm.trans h2
      have hnEq : n₁ = n₂ := by
        by_cases heqLen : n₁ = n₂
        · exact heqLen
        · exfalso
          by_cases hlt : n₁ < n₂
          · have heq := hOrbEq n₁
            have hm1 : (i₁ + n₁) % n₁ = i₁ := by
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi₁Lt]
            have hlhs : c₁[(i₁ + n₁) % n₁]'(Nat.mod_lt _ (by omega)) = b :=
              (getElem_congr_idx c₁ hm1 _ hi₁Lt).trans hi₁
            rw [hlhs, ← hi₂] at heq
            have hv := nodup_getElem_inj hc₂.2.1 i₂ ((i₂ + n₁) % n₂) hi₂Lt
              (Nat.mod_lt _ (by omega)) heq
            by_cases hwrap : i₂ + n₁ < n₂
            · rw [Nat.mod_eq_of_lt hwrap] at hv; omega
            · have hlt2 : i₂ + n₁ - n₂ < n₂ := by omega
              have hmod2 : (i₂ + n₁) % n₂ = i₂ + n₁ - n₂ := by
                have hsplit : i₂ + n₁ = (i₂ + n₁ - n₂) + n₂ := by omega
                calc
                  (i₂ + n₁) % n₂ = ((i₂ + n₁ - n₂) + n₂) % n₂ :=
                    congrArg (fun x => x % n₂) hsplit
                  _ = (i₂ + n₁ - n₂) % n₂ := Nat.add_mod_right _ _
                  _ = i₂ + n₁ - n₂ := Nat.mod_eq_of_lt hlt2
              rw [hmod2] at hv; omega
          · have hgt : n₂ < n₁ := by omega
            have heq := hOrbEq n₂
            have hm2 : (i₂ + n₂) % n₂ = i₂ := by
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi₂Lt]
            have hrhs : c₂[(i₂ + n₂) % n₂]'(Nat.mod_lt _ (by omega)) = b :=
              (getElem_congr_idx c₂ hm2 _ hi₂Lt).trans hi₂
            rw [hrhs, ← hi₁] at heq
            have hv := nodup_getElem_inj hc₁.2.1 ((i₁ + n₂) % n₁) i₁
              (Nat.mod_lt _ (by omega)) hi₁Lt heq
            by_cases hwrap : i₁ + n₂ < n₁
            · rw [Nat.mod_eq_of_lt hwrap] at hv; omega
            · have hlt2 : i₁ + n₂ - n₁ < n₁ := by omega
              have hmod2 : (i₁ + n₂) % n₁ = i₁ + n₂ - n₁ := by
                have hsplit : i₁ + n₂ = (i₁ + n₂ - n₁) + n₁ := by omega
                calc
                  (i₁ + n₂) % n₁ = ((i₁ + n₂ - n₁) + n₁) % n₁ :=
                    congrArg (fun x => x % n₁) hsplit
                  _ = (i₁ + n₂ - n₁) % n₁ := Nat.add_mod_right _ _
                  _ = i₁ + n₂ - n₁ := Nat.mod_eq_of_lt hlt2
              rw [hmod2] at hv; omega
      let r := (i₁ + n₁ - i₂ % n₁) % n₁
      have hrLt : r < n₁ := Nat.mod_lt _ (by omega)
      refine ⟨r, hrLt, ?_⟩
      apply List.ext_getElem
      · rw [rotateList_length]; exact hnEq
      · intro j hj1 hj2
        rw [getElem_rotateList r c₁ j hj1]
        have hi2LtN1 : i₂ < n₁ := by omega
        let t := (j + n₁ - i₂) % n₁
        have ht := hOrbEq t
        have hm2 : (i₂ + t) % n₂ = j := by
          rw [← hnEq]
          have hjLt : j < n₁ := by rw [rotateList_length] at hj1; exact hj1
          calc
            (i₂ + (j + n₁ - i₂) % n₁) % n₁
                = (i₂ % n₁ + (j + n₁ - i₂) % n₁) % n₁ := by rw [Nat.mod_eq_of_lt hi2LtN1]
            _ = (i₂ + (j + n₁ - i₂)) % n₁ := by rw [← Nat.add_mod]
            _ = (j + n₁) % n₁ := by congr 1; omega
            _ = j := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hjLt]
        have hm1 : (i₁ + t) % n₁ = (j + r) % n₁ := by
          dsimp [r, t]
          rw [Nat.mod_eq_of_lt hi2LtN1]
          calc
            (i₁ + (j + n₁ - i₂) % n₁) % n₁
                = (i₁ % n₁ + (j + n₁ - i₂) % n₁) % n₁ := by rw [Nat.mod_eq_of_lt hi₁Lt]
            _ = (i₁ + (j + n₁ - i₂)) % n₁ := by rw [← Nat.add_mod]
            _ = (j + (i₁ + n₁ - i₂)) % n₁ := by congr 1; omega
            _ = (j % n₁ + (i₁ + n₁ - i₂) % n₁) % n₁ := by rw [Nat.add_mod]
            _ = (j + (i₁ + n₁ - i₂) % n₁) % n₁ := by
                  have hjLt : j < n₁ := by rw [rotateList_length] at hj1; exact hj1
                  rw [Nat.mod_eq_of_lt hjLt]
        have hlhs : c₁[(j + r) % c₁.length]'(Nat.mod_lt _ (by omega)) =
            c₁[(i₁ + t) % n₁]'(Nat.mod_lt _ (by omega)) :=
          getElem_congr_idx c₁ hm1.symm _ _
        have hrhs : c₂[(i₂ + t) % n₂]'(Nat.mod_lt _ (by omega)) = c₂[j]'hj2 :=
          getElem_congr_idx c₂ hm2 _ hj2
        exact (hlhs.trans ht).trans hrhs
    · rintro ⟨r, _, hrot⟩
      subst hrot
      have hpos : 0 < c₁.length := by have := hc₁.1; omega
      let b := c₁[0]'hpos
      have hb1 : b ∈ c₁ := List.getElem_mem hpos
      have hb2 : b ∈ rotateList r c₁ := (mem_rotateList_iff b r c₁).mpr hb1
      exact ⟨b, hb1, hb2⟩
  refine ⟨hInjSucc, hInjPred, hShareIffRot, ?_, ?_, cycleShift_reverse_cancel c₁ hc₁.2.1⟩
  · intro hNoRot b hb1 hb2
    rcases hShareIffRot.mp ⟨b, hb1, hb2⟩ with ⟨r, _, hrot⟩
    exact hNoRot r hrot
  · intro r
    refine ⟨?_, cycleShift_rotateList_eq r c₁ hc₁.2.1⟩
    have hlen := rotateList_length r c₁
    refine ⟨by rw [hlen]; exact hc₁.1, rotateList_nodup r c₁ hc₁.2.1, ?_⟩
    intro i hi
    rw [getElem_rotateList r c₁ i hi, getElem_rotateList r c₁]
    have hpos : 0 < c₁.length := by have := hc₁.1; omega
    have hstep := hc₁.2.2 ((i + r) % c₁.length) (Nat.mod_lt _ hpos)
    rw [hstep]
    congr 1
    apply getElem_congr_idx c₁
    rw [hlen]
    calc
      ((i + r) % c₁.length + 1) % c₁.length
          = ((i + r) % c₁.length + 1 % c₁.length) % c₁.length := by
            have h1lt : 1 < c₁.length := by have := hc₁.1; omega
            rw [Nat.mod_eq_of_lt h1lt]
      _ = (i + r + 1) % c₁.length := by rw [← Nat.add_mod]
      _ = (i + 1 + r) % c₁.length := by congr 1; omega
      _ = ((i + 1) % c₁.length + r % c₁.length) % c₁.length := by rw [Nat.add_mod]
      _ = ((i + 1) % c₁.length + r) % c₁.length := by
            conv => rhs; rw [Nat.add_mod ((i + 1) % c₁.length) r, Nat.mod_mod]

-- ============================================================================
-- 2. `CommittedEscrow` Irrevocability, Replay Immunity, and `P_cap = 1` Deadlock
-- ============================================================================

/-- Local neighbor-only readiness check around carrier `i` (`pred -> i -> succ`) without
    whole-cycle `CommittedEscrow`. -/
def localTwoNeighborCheck {V K : Nat}
    (loc : Fin K → Fin V) (ready : Fin K → Bool) (target : Fin K → Option (Fin V))
    (pred i succ : Fin K) : Bool :=
  ready pred && ready i && ready succ &&
    (target pred == some (loc i)) && (target i == some (loc succ))

/-- **Theorem 2.1a (4-Ring `A -> B -> C -> D -> A` Neighbor-Check Counterexample):**
    On the saturated 4-ring `A(0) -> B(1) -> C(2) -> D(3) -> A(0)` (`cap = 1`, `loc = id`),
    when `D, A, B` are locally ready along the ring (`3 -> 0 -> 1 -> 2`) while `C(2)` is unready
    (or retargeted to an open side vessel `E(4)` on `Fin 5`):
    1. `A(0)` sees both immediate neighbors `D(3)` and `B(1)` ready (`localTwoNeighborCheck = true`);
    2. Moving the ready subset `{D, A, B}` overflows `C`'s vessel (`countAt 2 = 2 > 1 = cap 2`)
       and vacates `D`'s vessel (`countAt 3 = 0`, `inCount ≠ outCount`);
    3. Even if `C(2)` simultaneously moves to an open side vessel `E(4)` on `Fin 5`, shifting
       `{D, A, B}` along the ring breaks closed-contour conservation on `D`'s vessel (`in_3 = 0 ≠ 1 = out_3`);
    4. Forcing all 4 carriers around `A -> B -> C -> D -> A` moves `C(2)` despite `ready C = false`. -/
theorem four_ring_neighbor_check_counterexample :
    let loc4 : Fin 4 → Fin 4 := fun i => i
    let cap4 : Fin 4 → Nat := fun _ => 1
    let ready4 : Fin 4 → Bool := fun
      | ⟨2, _⟩ => false
      | _ => true
    let target4 : Fin 4 → Option (Fin 4) := fun
      | ⟨0, _⟩ => some ⟨1, by decide⟩
      | ⟨1, _⟩ => some ⟨2, by decide⟩
      | ⟨2, _⟩ => none
      | ⟨3, _⟩ => some ⟨0, by decide⟩
    let locPartial4 : Fin 4 → Fin 4 := fun i =>
      if ready4 i then (target4 i).getD (loc4 i) else loc4 i
    let locForced4 : Fin 4 → Fin 4 := fun i => ⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
    let loc5 : Fin 4 → Fin 5 := fun i => ⟨i.val, by omega⟩
    let locRetarget5 : Fin 4 → Fin 5 := fun
      | ⟨0, _⟩ => ⟨1, by decide⟩
      | ⟨1, _⟩ => ⟨2, by decide⟩
      | ⟨2, _⟩ => ⟨4, by decide⟩
      | ⟨3, _⟩ => ⟨0, by decide⟩
    (∀ v : Fin 4, countAt loc4 v = cap4 v) ∧
    localTwoNeighborCheck loc4 ready4 target4 ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ = true ∧
    ready4 ⟨2, by decide⟩ = false ∧
    countAt locPartial4 ⟨2, by decide⟩ = 2 ∧
    cap4 ⟨2, by decide⟩ < countAt locPartial4 ⟨2, by decide⟩ ∧
    countAt locPartial4 ⟨3, by decide⟩ = 0 ∧
    inCount loc4 locPartial4 ⟨3, by decide⟩ ≠ outCount loc4 locPartial4 ⟨3, by decide⟩ ∧
    (inCount loc5 locRetarget5 ⟨3, by decide⟩ = 0 ∧ outCount loc5 locRetarget5 ⟨3, by decide⟩ = 1) ∧
    (locForced4 ⟨2, by decide⟩ ≠ loc4 ⟨2, by decide⟩ ∧ ready4 ⟨2, by decide⟩ = false) := by
  decide

/-- Three-stage local negotiation phase matching `pm` (`src/genesis/collective.rs`). -/
inductive NegotiationPhase where
  | Idle : NegotiationPhase
  | Probing : NegotiationPhase
  | CommittedEscrow : NegotiationPhase
  deriving DecidableEq, Repr

/-- Per-berth local state in a `Mode 4` negotiated vessel world. -/
structure EscrowNodeState (V B : Nat) where
  loc : Fin V
  phase : NegotiationPhase
  mutuallyCommitted : Bool
  epoch : Nat
  target : Option (Fin V)
  lockedSucc : Option (Fin B × Nat)
  lockedPred : Option (Fin B × Nat)
  deriving DecidableEq, Repr

structure CollectiveWorld (V B : Nat) where
  cap : Fin V → Nat
  nodes : Fin B → EscrowNodeState V B

def worldLoc {V B : Nat} (st : CollectiveWorld V B) : Fin B → Fin V :=
  fun b => (st.nodes b).loc

/-- Explicit `Abort` on a single berth: exits `CommittedEscrow`, clears locks, and increments `epoch`. -/
def abortEscrowNode {V B : Nat} (n : EscrowNodeState V B) : EscrowNodeState V B :=
  { n with
    phase := .Idle
    mutuallyCommitted := false
    epoch := n.epoch + 1
    target := none
    lockedSucc := none
    lockedPred := none }

/-- Legal non-abort, non-collective local negotiation step on berth `b`:
    once `phase = .CommittedEscrow`, `loc`, `epoch`, `target`, and `lockedSucc` are irrevocable
    (only `mutuallyCommitted` may advance from `false` to `true` upon Phase-2 completion). -/
def LegalEscrowNegotiationStep {V B : Nat} (n n' : EscrowNodeState V B) : Prop :=
  n'.loc = n.loc ∧
  n.epoch ≤ n'.epoch ∧
  (n.phase = .CommittedEscrow →
    n'.phase = .CommittedEscrow ∧
    n'.epoch = n.epoch ∧
    n'.target = n.target ∧
    n'.lockedSucc = n.lockedSucc)

def escrowEdgeOk {V B : Nat} (st : CollectiveWorld V B)
    (e₀ : Nat) (cur nxt : Fin B) : Bool :=
  let nc := st.nodes cur
  let nn := st.nodes nxt
  (nc.phase == .CommittedEscrow) &&
  nc.mutuallyCommitted &&
  (nc.epoch == e₀) &&
  (nn.epoch == e₀) &&
  (nc.lockedSucc == some (nxt, e₀)) &&
  (nn.lockedPred == some (cur, e₀)) &&
  (nc.target == some nn.loc) &&
  (nc.loc != nn.loc)

/-- Whole-contour verification check for `applyConfirmedCollectiveShift`:
    checks simple cycle `k ≥ 2`, `CommittedEscrow` + `mutuallyCommitted` on **every** participant,
    uniform `epoch` across the entire closed contour, symmetric `(mark, epoch)` locks, and
    `target = some (loc succ)` with `loc ≠ loc succ`. -/
def isConfirmedEscrowCycleBool {V B : Nat}
    (st : CollectiveWorld V B) (cyc : List (Fin B)) : Bool :=
  match cyc with
  | [] => false
  | [_] => false
  | b₀ :: b₁ :: rest =>
    let full := b₀ :: b₁ :: rest
    let e₀ := (st.nodes b₀).epoch
    decide full.Nodup &&
    (List.finRange full.length).all (fun idx =>
      escrowEdgeOk st e₀ (full[idx.val]'idx.isLt)
        (full[(idx.val + 1) % full.length]'(Nat.mod_lt _ (by simp [full]))))

def shiftedEscrowNodes {V B : Nat}
    (st : CollectiveWorld V B) (cyc : List (Fin B)) (b : Fin B) : EscrowNodeState V B :=
  if b ∈ cyc then
    { loc := (st.nodes (cycleShift cyc b)).loc
      phase := .Idle
      mutuallyCommitted := false
      epoch := (st.nodes b).epoch + 1
      target := none
      lockedSucc := none
      lockedPred := none }
  else
    st.nodes b

/-- **Indivisible Composite Transition Primitive (`applyConfirmedCollectiveShift`):**
    verifies `isConfirmedEscrowCycleBool st cyc` across the **entire** closed contour, then
    atomically shifts every participant `b ∈ cyc` by `1` vessel (`loc (cycleShift cyc b)`),
    increments `epoch` by `+1`, and clears negotiation flags/locks on all contour participants. -/
def applyConfirmedCollectiveShift {V B : Nat}
    (st : CollectiveWorld V B) (cyc : List (Fin B)) : CollectiveWorld V B :=
  if isConfirmedEscrowCycleBool st cyc then
    { cap := st.cap, nodes := shiftedEscrowNodes st cyc }
  else
    st

-- Bijection invariance of `countFin`:

theorem listPredCount_eq_of_nodup_same_mem {α : Type} (p : α → Bool) :
    ∀ (xs ys : List α), xs.Nodup → ys.Nodup → (∀ a, a ∈ xs ↔ a ∈ ys) →
      listPredCount p xs = listPredCount p ys
  | [], ys, _, _, hmem => by
    cases ys with
    | nil => rfl
    | cons y rest => nomatch (hmem y).mpr (List.Mem.head rest)
  | x :: xs, ys, hnx, hny, hmem => by
    rcases List.nodup_cons.mp hnx with ⟨hxNot, hnxTail⟩
    rcases list_mem_split ((hmem x).mp (List.Mem.head xs)) with ⟨l₁, l₂, rfl⟩
    rcases nodup_remove_middle l₁ l₂ hny with ⟨hx1, hx2, hnyRest⟩
    have hmemTail : ∀ a, a ∈ xs ↔ a ∈ l₁ ++ l₂ := by
      intro a
      constructor
      · intro ha
        have hm := (hmem a).mp (List.Mem.tail x ha)
        simp only [List.mem_append, List.mem_cons] at hm ⊢
        rcases hm with h1 | rfl | h2
        · exact Or.inl h1
        · exact absurd ha hxNot
        · exact Or.inr h2
      · intro ha
        have hm : a ∈ l₁ ++ x :: l₂ := by
          simp only [List.mem_append, List.mem_cons] at ha ⊢
          exact ha.elim Or.inl (fun h2 => Or.inr (Or.inr h2))
        have hmx := (hmem a).mpr hm
        simp only [List.mem_cons] at hmx
        rcases hmx with rfl | htail
        · simp only [List.mem_append] at ha
          exact absurd ha (fun h => h.elim hx1 hx2)
        · exact htail
    have ih := listPredCount_eq_of_nodup_same_mem p xs (l₁ ++ l₂) hnxTail hnyRest hmemTail
    dsimp [listPredCount]
    rw [listPredCount_append, listPredCount]
    rw [listPredCount_append] at ih
    omega

theorem listPredCount_map {α β : Type} (p : β → Bool) (f : α → β) :
    ∀ xs : List α, listPredCount p (xs.map f) = listPredCount (fun a => p (f a)) xs
  | [] => rfl
  | _ :: rest => by rw [List.map_cons]; dsimp [listPredCount]; rw [listPredCount_map p f rest]

theorem countFin_eq_listPredCount_finRange :
    ∀ {n : Nat} (p : Fin n → Bool), countFin p = listPredCount p (List.finRange n)
  | 0, _ => rfl
  | m + 1, p => by
    rw [List.finRange_succ]
    unfold countFin
    dsimp [listPredCount]
    rw [countFin_eq_listPredCount_finRange (fun i => p i.succ), listPredCount_map]

theorem countFin_bijection_invariant {n : Nat} (p : Fin n → Bool)
    (π πInv : Fin n → Fin n)
    (hLeft : ∀ i, πInv (π i) = i) (hRight : ∀ i, π (πInv i) = i) :
    countFin (fun i => p (π i)) = countFin p := by
  rw [countFin_eq_listPredCount_finRange, countFin_eq_listPredCount_finRange,
      ← listPredCount_map p π]
  rcases finRange_nodup_and_mem n with ⟨hnd, hmem⟩
  have hndMap : ((List.finRange n).map π).Nodup :=
    nodup_map_of_injective π (fun a b hab => by rw [← hLeft a, ← hLeft b, hab])
      (List.finRange n) hnd
  apply listPredCount_eq_of_nodup_same_mem p ((List.finRange n).map π) (List.finRange n) hndMap hnd
  intro a
  exact ⟨fun _ => hmem a, fun _ => List.mem_map.mpr ⟨πInv a, hmem (πInv a), hRight a⟩⟩

theorem isConfirmedEscrowCycleBool_rotateOne {V B : Nat}
    (st : CollectiveWorld V B) (cyc : List (Fin B)) :
    isConfirmedEscrowCycleBool st (rotateOne cyc) = isConfirmedEscrowCycleBool st cyc := by
  cases cyc with
  | nil => rfl
  | cons b₀ rest =>
    cases rest with
    | nil => rfl
    | cons b₁ tail =>
      let full := b₀ :: b₁ :: tail
      let rot := rotateOne full
      have hlenFull : 2 ≤ full.length := by simp [full]
      have hlenRot : rot.length = full.length := rotateOne_length full
      apply Bool.eq_iff_iff.mpr
      have hUnfoldRot : isConfirmedEscrowCycleBool st rot =
          (decide rot.Nodup &&
            (List.finRange rot.length).all (fun idx =>
              escrowEdgeOk st (st.nodes b₁).epoch (rot[idx.val]'idx.isLt)
                (rot[(idx.val + 1) % rot.length]'(Nat.mod_lt _ (by rw [hlenRot]; omega))))) := by
        cases tail with
        | nil => rfl
        | cons _ _ => rfl
      have hUnfoldFull : isConfirmedEscrowCycleBool st full =
          (decide full.Nodup &&
            (List.finRange full.length).all (fun idx =>
              escrowEdgeOk st (st.nodes b₀).epoch (full[idx.val]'idx.isLt)
                (full[(idx.val + 1) % full.length]'(Nat.mod_lt _ (by omega))))) := rfl
      rw [hUnfoldRot, hUnfoldFull]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      rcases finRange_nodup_and_mem full.length with ⟨_, hmemFull⟩
      rcases finRange_nodup_and_mem rot.length with ⟨_, hmemRot⟩
      constructor
      · rintro ⟨hndRot, hallRot⟩
        have hndFull : full.Nodup := by
          have hback : rotateList (rot.length - 1) rot = full := by
            apply List.ext_getElem
            · rw [rotateList_length, hlenRot]
            · intro j hj1 hj2
              rw [getElem_rotateList _ rot j hj1, getElem_rotateOne full]
              apply getElem_congr_idx full
              rw [hlenRot]
              have h1lt : 1 < full.length := by omega
              calc
                (((j + (full.length - 1)) % full.length + 1) % full.length)
                    = (j + (full.length - 1) + 1) % full.length :=
                      mod_add_one_mod (j + (full.length - 1)) full.length h1lt
                _ = (j + full.length) % full.length := by
                      exact congrArg (· % full.length) (by omega)
                _ = j := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj2]
          rw [← hback]
          exact rotateList_nodup (rot.length - 1) rot hndRot
        let lastVal : Nat := rot.length - 1
        have hlastLt : lastVal < rot.length := by dsimp [lastVal]; rw [hlenRot]; omega
        have hlast := hallRot ⟨lastVal, hlastLt⟩ (hmemRot ⟨lastVal, hlastLt⟩)
        dsimp only at hlast
        have hcurLast : rot[lastVal]'hlastLt = b₀ := by
          rw [getElem_rotateOne full lastVal hlastLt]
          have hm : (lastVal + 1) % full.length = 0 := by
            dsimp [lastVal]; rw [hlenRot, Nat.sub_add_cancel (by omega), Nat.mod_self]
          exact getElem_congr_idx full hm _ (by simp [full])
        have he01 : (st.nodes b₀).epoch = (st.nodes b₁).epoch := by
          rw [hcurLast] at hlast
          unfold escrowEdgeOk at hlast
          simp only [Bool.and_eq_true, beq_iff_eq] at hlast
          exact hlast.1.1.1.1.1.2
        refine ⟨hndFull, ?_⟩
        intro idx _
        let rVal : Nat := (idx.val + full.length - 1) % full.length
        have hrLt : rVal < rot.length := by
          dsimp [rVal]; rw [hlenRot]; exact Nat.mod_lt _ (by omega)
        have hr := hallRot ⟨rVal, hrLt⟩ (hmemRot ⟨rVal, hrLt⟩)
        dsimp only at hr
        have hm1 : (rVal + 1) % full.length = idx.val := by
          dsimp [rVal]
          have h1lt : 1 < full.length := by omega
          calc
            (((idx.val + full.length - 1) % full.length + 1) % full.length)
                = (idx.val + full.length - 1 + 1) % full.length :=
                  mod_add_one_mod (idx.val + full.length - 1) full.length h1lt
            _ = (idx.val + full.length) % full.length := by
                  exact congrArg (· % full.length) (by omega)
            _ = idx.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt idx.isLt]
        have hcurEq : rot[rVal]'hrLt = full[idx.val]'idx.isLt := by
          rw [getElem_rotateOne full rVal hrLt]
          exact getElem_congr_idx full hm1 _ idx.isLt
        have hnxtEq : rot[(rVal + 1) % rot.length]'(Nat.mod_lt _ (by rw [hlenRot]; omega)) =
            full[(idx.val + 1) % full.length]'(Nat.mod_lt _ (by omega)) := by
          rw [getElem_rotateOne full]
          apply getElem_congr_idx full
          rw [hlenRot, hm1]
        rw [hcurEq, hnxtEq, ← he01] at hr
        exact hr
      · rintro ⟨hndFull, hallFull⟩
        have h0 := hallFull ⟨0, by omega⟩ (hmemFull ⟨0, by omega⟩)
        dsimp only at h0
        have hnxt0 : full[(0 + 1) % full.length]'(Nat.mod_lt _ (by omega)) = b₁ := by
          have hm : (0 + 1) % full.length = 1 := Nat.mod_eq_of_lt (by omega)
          exact getElem_congr_idx full hm _ (by simp [full])
        have he10 : (st.nodes b₁).epoch = (st.nodes b₀).epoch := by
          rw [hnxt0] at h0
          unfold escrowEdgeOk at h0
          simp only [Bool.and_eq_true, beq_iff_eq] at h0
          exact h0.1.1.1.1.2
        refine ⟨rotateOne_nodup full hndFull, ?_⟩
        rintro ⟨rVal, hrLt⟩ _
        dsimp only
        let fVal : Nat := (rVal + 1) % full.length
        have hfLt : fVal < full.length := Nat.mod_lt _ (by omega)
        have hf := hallFull ⟨fVal, hfLt⟩ (hmemFull ⟨fVal, hfLt⟩)
        dsimp only at hf
        have hcurEq : rot[rVal]'hrLt = full[fVal]'hfLt :=
          getElem_rotateOne full rVal hrLt
        have hnxtEq : rot[(rVal + 1) % rot.length]'(Nat.mod_lt _ (by rw [hlenRot]; omega)) =
            full[(fVal + 1) % full.length]'(Nat.mod_lt _ (by omega)) := by
          rw [getElem_rotateOne full]
          apply getElem_congr_idx full
          dsimp [fVal]; rw [hlenRot]
        rw [hcurEq, hnxtEq, he10]
        exact hf

theorem isConfirmedEscrowCycleBool_rotateList {V B : Nat}
    (st : CollectiveWorld V B) :
    ∀ (r : Nat) (cyc : List (Fin B)),
      isConfirmedEscrowCycleBool st (rotateList r cyc) = isConfirmedEscrowCycleBool st cyc
  | 0, _ => rfl
  | r + 1, cyc => by
    unfold rotateList
    rw [advance_succ]
    change isConfirmedEscrowCycleBool st (rotateOne (rotateList r cyc)) = _
    rw [isConfirmedEscrowCycleBool_rotateOne, isConfirmedEscrowCycleBool_rotateList st r cyc]

theorem applyConfirmedCollectiveShift_of_false {V B : Nat}
    (s : CollectiveWorld V B) (c : List (Fin B))
    (hf : isConfirmedEscrowCycleBool s c = false) :
    applyConfirmedCollectiveShift s c = s := by
  unfold applyConfirmedCollectiveShift
  rw [hf]
  rfl

/-- **Theorem 2.1b (`CommittedEscrow` Irrevocability, Berth Conservation, Rotation Invariance,
    and Permanent Replay Immunity):**
    For any vessel system `st : CollectiveWorld V B` and candidate contour `cyc : List (Fin B)`:
    1. **Escrow irrevocability:** along any sequence of `LegalEscrowNegotiationStep`s (without
       `Abort` or `applyConfirmedCollectiveShift`), every berth in `CommittedEscrow` keeps its
       exact `(loc, phase, epoch, target, lockedSucc)`;
    2. **Leaderless rotation invariance:** for every `r : Nat`,
       `isConfirmedEscrowCycleBool st (rotateList r cyc) = isConfirmedEscrowCycleBool st cyc` and
       `applyConfirmedCollectiveShift st (rotateList r cyc) = applyConfirmedCollectiveShift st cyc`;
    3. **Exact per-vessel berth conservation (`0 ≤ countAt ≤ cap`):** for every `v : Fin V`,
       `countAt (worldLoc (applyConfirmedCollectiveShift st cyc)) v = countAt (worldLoc st) v`,
       hence `∀ v, countAt (worldLoc st) v ≤ st.cap v` implies
       `∀ v, countAt (worldLoc (applyConfirmedCollectiveShift st cyc)) v ≤ st.cap v`;
    4. **Atomic `+1` epoch advance and replay immunity:** whenever
       `isConfirmedEscrowCycleBool st cyc = true`, `st' := applyConfirmedCollectiveShift st cyc`
       moves every `b ∈ cyc` to `(st.nodes (cycleShift cyc b)).loc ≠ (st.nodes b).loc`, bumps
       `(st'.nodes b).epoch = (st.nodes b).epoch + 1`, resets `(st'.nodes b).phase = .Idle`,
       satisfies `isConfirmedEscrowCycleBool st' (rotateList r cyc) = false` (and
       `applyConfirmedCollectiveShift st' (rotateList r cyc) = st'`) for all `r : Nat`, and
       invalidates every pre-shift `(b, (st.nodes b).epoch)` confirmation across **all** future
       epoch-monotone states `st₂` (`(st.nodes b).epoch ≠ (st₂.nodes b).epoch`). -/
theorem escrow_irrevocability_and_confirmed_collective_shift_safety {V B : Nat}
    (st : CollectiveWorld V B) (cyc : List (Fin B)) :
    (∀ (n n' : EscrowNodeState V B),
      LegalEscrowNegotiationStep n n' → n.phase = .CommittedEscrow →
      n'.loc = n.loc ∧ n'.phase = .CommittedEscrow ∧
      n'.epoch = n.epoch ∧ n'.target = n.target ∧ n'.lockedSucc = n.lockedSucc) ∧
    (∀ r : Nat,
      isConfirmedEscrowCycleBool st (rotateList r cyc) = isConfirmedEscrowCycleBool st cyc ∧
      applyConfirmedCollectiveShift st (rotateList r cyc) = applyConfirmedCollectiveShift st cyc) ∧
    (∀ v : Fin V,
      countAt (worldLoc (applyConfirmedCollectiveShift st cyc)) v = countAt (worldLoc st) v) ∧
    ((∀ v : Fin V, countAt (worldLoc st) v ≤ st.cap v) →
      ∀ v : Fin V, countAt (worldLoc (applyConfirmedCollectiveShift st cyc)) v ≤ st.cap v) ∧
    (isConfirmedEscrowCycleBool st cyc = true →
      let st' := applyConfirmedCollectiveShift st cyc
      (∀ b ∈ cyc,
        (st'.nodes b).loc = (st.nodes (cycleShift cyc b)).loc ∧
        (st'.nodes b).loc ≠ (st.nodes b).loc ∧
        (st'.nodes b).epoch = (st.nodes b).epoch + 1 ∧
        (st'.nodes b).phase = .Idle) ∧
      (∀ r : Nat,
        isConfirmedEscrowCycleBool st' (rotateList r cyc) = false ∧
        applyConfirmedCollectiveShift st' (rotateList r cyc) = st') ∧
      (∀ (st₂ : CollectiveWorld V B),
        (∀ b : Fin B, (st'.nodes b).epoch ≤ (st₂.nodes b).epoch) →
        ∀ b ∈ cyc, (st.nodes b).epoch ≠ (st₂.nodes b).epoch)) := by
  have hEscrow : ∀ (n n' : EscrowNodeState V B),
      LegalEscrowNegotiationStep n n' → n.phase = .CommittedEscrow →
      n'.loc = n.loc ∧ n'.phase = .CommittedEscrow ∧
      n'.epoch = n.epoch ∧ n'.target = n.target ∧ n'.lockedSucc = n.lockedSucc := by
    intro n n' hleg hesc
    rcases hleg with ⟨hloc, _, himp⟩
    rcases himp hesc with ⟨hp, he, ht, hl⟩
    exact ⟨hloc, hp, he, ht, hl⟩
  have hNdOfOk : isConfirmedEscrowCycleBool st cyc = true → cyc.Nodup := by
    cases cyc with
    | nil => intro h; simp [isConfirmedEscrowCycleBool] at h
    | cons b₀ rest =>
      cases rest with
      | nil => intro h; simp [isConfirmedEscrowCycleBool] at h
      | cons b₁ tail =>
        intro h
        unfold isConfirmedEscrowCycleBool at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.1
  have hRot : ∀ r : Nat,
      isConfirmedEscrowCycleBool st (rotateList r cyc) = isConfirmedEscrowCycleBool st cyc ∧
      applyConfirmedCollectiveShift st (rotateList r cyc) = applyConfirmedCollectiveShift st cyc := by
    intro r
    have hc := isConfirmedEscrowCycleBool_rotateList st r cyc
    refine ⟨hc, ?_⟩
    unfold applyConfirmedCollectiveShift
    rw [hc]
    cases hok : isConfirmedEscrowCycleBool st cyc
    · rfl
    · simp only [↓reduceIte]
      have hnd := hNdOfOk hok
      have hsh := cycleShift_rotateList_eq r cyc hnd
      congr 1; funext b
      unfold shiftedEscrowNodes
      have hm := mem_rotateList_iff b r cyc
      by_cases hb : b ∈ cyc
      · have hbr : b ∈ rotateList r cyc := hm.mpr hb
        simp [hb, hbr, hsh]
      · have hbr : b ∉ rotateList r cyc := fun hr => hb (hm.mp hr)
        simp [hb, hbr]
  have hCountEq : ∀ v : Fin V,
      countAt (worldLoc (applyConfirmedCollectiveShift st cyc)) v = countAt (worldLoc st) v := by
    intro v
    unfold applyConfirmedCollectiveShift
    cases hok : isConfirmedEscrowCycleBool st cyc
    · simp
    · simp only [↓reduceIte]
      have hnd := hNdOfOk hok
      have hLocEq : worldLoc { cap := st.cap, nodes := shiftedEscrowNodes st cyc } =
          (fun b => worldLoc st (cycleShift cyc b)) := by
        funext b
        dsimp [worldLoc, shiftedEscrowNodes]
        by_cases hb : b ∈ cyc
        · simp [hb]
        · simp [hb, cycleShift_not_mem cyc b hb]
      rw [hLocEq]
      unfold countAt
      have hndRev : cyc.reverse.Nodup := nodup_reverse_of_nodup cyc hnd
      have hLeft := cycleShift_reverse_cancel cyc hnd
      have hRight : ∀ b : Fin B, cycleShift cyc (cycleShift cyc.reverse b) = b := by
        intro b
        have h := cycleShift_reverse_cancel cyc.reverse hndRev b
        simpa [List.reverse_reverse] using h
      exact countFin_bijection_invariant (fun b => worldLoc st b == v)
        (cycleShift cyc) (cycleShift cyc.reverse) hLeft hRight
  refine ⟨hEscrow, hRot, hCountEq, fun hCap v => by rw [hCountEq v]; exact hCap v, ?_⟩
  intro hok
  dsimp only
  generalize hSt' : applyConfirmedCollectiveShift st cyc = st'
  have hnd := hNdOfOk hok
  have hMoved : ∀ b ∈ cyc,
      (st'.nodes b).loc = (st.nodes (cycleShift cyc b)).loc ∧
      (st'.nodes b).loc ≠ (st.nodes b).loc ∧
      (st'.nodes b).epoch = (st.nodes b).epoch + 1 ∧
      (st'.nodes b).phase = .Idle := by
    intro b hb
    have hst' : st'.nodes b =
        { loc := (st.nodes (cycleShift cyc b)).loc, phase := .Idle,
          mutuallyCommitted := false, epoch := (st.nodes b).epoch + 1,
          target := none, lockedSucc := none, lockedPred := none } := by
      rw [← hSt']
      unfold applyConfirmedCollectiveShift
      rw [hok]
      simp only [↓reduceIte, shiftedEscrowNodes, ite_true_eq hb]
    rw [hst']
    refine ⟨rfl, ?_, rfl, rfl⟩
    cases hcyc : cyc with
    | nil => rw [hcyc] at hok; simp [isConfirmedEscrowCycleBool] at hok
    | cons b₀ rest =>
      cases hrest : rest with
      | nil => rw [hcyc, hrest] at hok; simp [isConfirmedEscrowCycleBool] at hok
      | cons b₁ tail =>
        let full := b₀ :: b₁ :: tail
        have hbFull : b ∈ full := by simpa [full, hcyc, hrest] using hb
        rcases exists_index_of_mem full hbFull with ⟨i, hi, hix⟩
        have hokFull : isConfirmedEscrowCycleBool st (b₀ :: b₁ :: tail) = true := by
          simpa [hcyc, hrest] using hok
        unfold isConfirmedEscrowCycleBool at hokFull
        simp only [Bool.and_eq_true, List.all_eq_true] at hokFull
        rcases finRange_nodup_and_mem full.length with ⟨_, hmemR⟩
        have hall := hokFull.2 ⟨i, hi⟩ (hmemR ⟨i, hi⟩)
        have hneLoc : (st.nodes (full[i]'hi)).loc ≠
            (st.nodes (full[(i + 1) % full.length]'(Nat.mod_lt _ (by simp [full])))).loc := by
          unfold escrowEdgeOk at hall
          simp only [Bool.and_eq_true, bne_iff_ne] at hall
          exact hall.2
        have hndFull : full.Nodup := by simpa [full, hcyc, hrest] using hnd
        have hsh : cycleShift (b₀ :: b₁ :: tail) b =
            full[(i + 1) % full.length]'(Nat.mod_lt _ (by simp [full])) := by
          subst hix
          exact cycleShift_getElem full hndFull i hi
        dsimp only
        rw [hsh, ← hix]
        exact Ne.symm hneLoc
  have hFalseAfter : isConfirmedEscrowCycleBool st' cyc = false := by
    cases hcyc : cyc with
    | nil => rfl
    | cons b₀ rest =>
      cases hrest : rest with
      | nil => rfl
      | cons b₁ tail =>
        have hb0 : b₀ ∈ cyc := by rw [hcyc]; exact List.Mem.head _
        have hpIdle := (hMoved b₀ hb0).2.2.2
        unfold isConfirmedEscrowCycleBool
        apply Bool.eq_false_iff.mpr
        intro htrue
        simp only [Bool.and_eq_true, List.all_eq_true] at htrue
        rcases finRange_nodup_and_mem (b₀ :: b₁ :: tail).length with ⟨_, hmR⟩
        have h0 := htrue.2 ⟨0, by simp⟩ (hmR ⟨0, by simp⟩)
        unfold escrowEdgeOk at h0
        simp only [Bool.and_eq_true, beq_iff_eq] at h0
        have hp := h0.1.1.1.1.1.1.1
        change (st'.nodes b₀).phase = .CommittedEscrow at hp
        rw [hpIdle] at hp
        nomatch hp
  refine ⟨hMoved, ?_, ?_⟩
  · intro r
    have hrf : isConfirmedEscrowCycleBool st' (rotateList r cyc) = false := by
      rw [isConfirmedEscrowCycleBool_rotateList st' r cyc, hFalseAfter]
    exact ⟨hrf, applyConfirmedCollectiveShift_of_false st' (rotateList r cyc) hrf⟩
  · intro st₂ hMono b hb
    have hBump := (hMoved b hb).2.2.1
    have hLe := hMono b
    omega

-- Bounded `P_cap` Probe Mailbox Model (`P_cap = 1` deadlock vs `P_cap ≥ k` `k`-round completion):

/-- Single cell inside a threshold participant's bounded probe mailbox. -/
structure ProbeCell (k : Nat) where
  origin : Fin k
  epoch : Nat
  pending : Bool
  deriving DecidableEq, Repr

/-- Ring state of `k` threshold participants exchanging bounded-capacity probe cells. -/
structure ProbeRingState (k : Nat) where
  epoch : Fin k → Nat
  buf : Fin k → List (ProbeCell k)
  returnedHome : Fin k → Bool
  hops : Nat
  drops : Nat

theorem probeRingState_ext {k : Nat} {s₁ s₂ : ProbeRingState k}
    (h1 : s₁.epoch = s₂.epoch) (h2 : s₁.buf = s₂.buf)
    (h3 : s₁.returnedHome = s₂.returnedHome)
    (h4 : s₁.hops = s₂.hops) (h5 : s₁.drops = s₂.drops) : s₁ = s₂ := by
  cases s₁; cases s₂; dsimp at h1 h2 h3 h4 h5; subst h1 h2 h3 h4 h5; rfl

/-- Step-0 probe state: each participant `u : Fin k` has seeded its own `(u, ep u, pending := true)`
    mark into slot `0` of its mailbox. -/
def initProbeRing (k : Nat) (ep : Fin k → Nat) : ProbeRingState k :=
  { epoch := ep
    buf := fun u => [{ origin := u, epoch := ep u, pending := true }]
    returnedHome := fun _ => false
    hops := 0
    drops := 0 }

/-- Splits a FIFO mailbox at its earliest `pending = true` entry (`none` if all entries were
    already forwarded). -/
def splitFirstPending {k : Nat} :
    List (ProbeCell k) → Option (List (ProbeCell k) × ProbeCell k × List (ProbeCell k))
  | [] => none
  | c :: cs =>
    if c.pending then
      some ([], c, cs)
    else
      match splitFirstPending cs with
      | none => none
      | some (pre, hit, suf) => some (c :: pre, hit, suf)

/-- Unified single-link FIFO probe forwarding operator `u → (u + 1) % k` with capacity `P_cap`
    (no simultaneous swap of occupied cells, no overwriting of foreign active cells, deduplication
    by `(origin, epoch)`, matching `forward_one_probe_hop` in `src/genesis/collective.rs`). -/
def forwardOneProbeHop {k : Nat} (P_cap : Nat) (hk : 2 ≤ k)
    (st : ProbeRingState k) (u : Fin k) : ProbeRingState k :=
  match splitFirstPending (st.buf u) with
  | none => st
  | some (pre, e, suf) =>
    let v : Fin k := ⟨ringSuccVal k u.val, (ringSuccVal_eq_mod hk u.isLt).2.1⟩
    let senderUpdated := pre ++ ({ e with pending := false } :: suf)
    if v == e.origin && (st.epoch v == e.epoch) then
      { st with
        buf := fun w => if w = u then senderUpdated else st.buf w
        returnedHome := fun w => if w = v then true else st.returnedHome w
        hops := st.hops + 1 }
    else if (st.buf v).any (fun c => (c.origin == e.origin) && (c.epoch == e.epoch)) then
      { st with
        buf := fun w => if w = u then senderUpdated else st.buf w
        hops := st.hops + 1 }
    else if (st.buf v).length < P_cap then
      let vUpdated := st.buf v ++ [{ origin := e.origin, epoch := e.epoch, pending := true }]
      { st with
        buf := fun w => if w = u then senderUpdated else if w = v then vUpdated else st.buf w
        hops := st.hops + 1 }
    else
      { st with drops := st.drops + 1 }

/-- One full sequential pass `u = 0, 1, ..., k - 1` of `forwardOneProbeHop P_cap`. -/
def oneProbeRound {k : Nat} (P_cap : Nat) (hk : 2 ≤ k) (st : ProbeRingState k) : ProbeRingState k :=
  run (forwardOneProbeHop P_cap hk) st (List.finRange k)

def ringPredVal (k w : Nat) : Nat :=
  if w = 0 then k - 1 else w - 1

def shiftBackVal (k u d : Nat) : Nat :=
  if d ≤ u then u - d else u + k - d

theorem shiftBackVal_lt {k u d : Nat} (_hk : 2 ≤ k) (hu : u < k) (hd : d < k) :
    shiftBackVal k u d < k := by
  dsimp [shiftBackVal]; split <;> omega

theorem shiftBackVal_inj {k u d₁ d₂ : Nat} (_hu : u < k) (hd₁ : d₁ < k) (hd₂ : d₂ < k)
    (heq : shiftBackVal k u d₁ = shiftBackVal k u d₂) : d₁ = d₂ := by
  dsimp [shiftBackVal] at heq
  split at heq <;> split at heq <;> omega

theorem ringPredVal_spec {k w : Nat} (hk : 2 ≤ k) (hw : w < k) :
    ringPredVal k w < k ∧ ringSuccVal k (ringPredVal k w) = w ∧
    ringPredVal k (ringSuccVal k w) = w := by
  dsimp [ringPredVal, ringSuccVal]
  refine ⟨by split <;> omega, ?_, ?_⟩
  · split
    · have h1 : k - 1 + 1 = k := by omega
      simp [h1]; omega
    · have h1 : w - 1 + 1 ≠ k := by omega
      simp [h1]; omega
  · split
    · simp; omega
    · simp

theorem shiftBackVal_pred {k w r : Nat} (_hk : 2 ≤ k) (hw : w < k) (hr : r + 1 < k) :
    shiftBackVal k (ringPredVal k w) r = shiftBackVal k w (r + 1) := by
  dsimp [shiftBackVal, ringPredVal]
  split <;> split <;> split <;> omega

theorem shiftBackVal_last_eq_succ {k u : Nat} (hk : 2 ≤ k) (hu : u < k) :
    shiftBackVal k u (k - 1) = ringSuccVal k u := by
  dsimp [shiftBackVal, ringSuccVal]
  split <;> split <;> omega

/-- Canonical forwarded prefix of length `len` on node `w`. -/
def forwardedPrefix {k : Nat} (hk : 2 ≤ k) (ep : Fin k → Nat) (w : Fin k) :
    ∀ len : Nat, len ≤ k → List (ProbeCell k)
  | 0, _ => []
  | m + 1, hm =>
    forwardedPrefix hk ep w m (by omega) ++
      [{ origin := ⟨shiftBackVal k w.val m, shiftBackVal_lt hk w.isLt (by omega)⟩
         epoch := ep ⟨shiftBackVal k w.val m, shiftBackVal_lt hk w.isLt (by omega)⟩
         pending := false }]

theorem forwardedPrefix_length {k : Nat} (hk : 2 ≤ k) (ep : Fin k → Nat) (w : Fin k) :
    ∀ (len : Nat) (hlen : len ≤ k), (forwardedPrefix hk ep w len hlen).length = len
  | 0, _ => rfl
  | m + 1, hm => by
    dsimp [forwardedPrefix]
    rw [List.length_append, forwardedPrefix_length hk ep w m (by omega)]
    rfl

theorem splitFirstPending_forwardedPrefix_append {k : Nat}
    (hk : 2 ≤ k) (ep : Fin k → Nat) (w : Fin k) :
    ∀ (len : Nat) (hlen : len ≤ k) (c : ProbeCell k) (tail : List (ProbeCell k)),
      c.pending = true →
      splitFirstPending (forwardedPrefix hk ep w len hlen ++ (c :: tail)) =
        some (forwardedPrefix hk ep w len hlen, c, tail) := by
  suffices ∀ (xs : List (ProbeCell k)) (c : ProbeCell k) (tail : List (ProbeCell k)),
      (∀ x ∈ xs, x.pending = false) → c.pending = true →
      splitFirstPending (xs ++ (c :: tail)) = some (xs, c, tail) by
    intro len hlen c tail hc
    apply this
    · clear c tail hc
      induction len with
      | zero => intro x hx; nomatch hx
      | succ m ih =>
        intro x hx
        dsimp [forwardedPrefix] at hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with h1 | rfl
        · exact ih (by omega) x h1
        · rfl
    · exact hc
  intro xs c tail hall hc
  induction xs with
  | nil => simp [splitFirstPending, hc]
  | cons a rest ih =>
    have ha := hall a (List.Mem.head rest)
    have hrest := ih (fun x hx => hall x (List.Mem.tail a hx))
    simp [splitFirstPending, ha, hrest]

theorem mem_forwardedPrefix_iff {k : Nat} (hk : 2 ≤ k) (ep : Fin k → Nat) (w : Fin k) :
    ∀ (len : Nat) (hlen : len ≤ k) (c : ProbeCell k),
      c ∈ forwardedPrefix hk ep w len hlen ↔
        ∃ d : Nat, ∃ hd : d < len,
          c = { origin := ⟨shiftBackVal k w.val d, shiftBackVal_lt hk w.isLt (Nat.lt_of_lt_of_le hd hlen)⟩
                epoch := ep ⟨shiftBackVal k w.val d, shiftBackVal_lt hk w.isLt (Nat.lt_of_lt_of_le hd hlen)⟩
                pending := false }
  | 0, _, c => by simp [forwardedPrefix]
  | m + 1, hm, c => by
    dsimp [forwardedPrefix]
    rw [List.mem_append, List.mem_singleton, mem_forwardedPrefix_iff hk ep w m (by omega) c]
    constructor
    · rintro (⟨d, hd, hc⟩ | hc)
      · exact ⟨d, by omega, hc⟩
      · exact ⟨m, by omega, hc⟩
    · rintro ⟨d, hd, hc⟩
      by_cases hdm : d < m
      · exact Or.inl ⟨d, hdm, hc⟩
      · have hdeq : d = m := by omega
        subst hdeq
        exact Or.inr hc

/-- Exact end-of-round state after `r` completed rounds (`0 ≤ r < k`) when `k ≤ P_cap`. -/
def expectedProbeRoundState {k : Nat} (hk : 2 ≤ k) (ep : Fin k → Nat)
    (r : Nat) (hr : r < k) : ProbeRingState k :=
  { epoch := ep
    buf := fun w =>
      forwardedPrefix hk ep w r (by omega) ++
        [{ origin := ⟨shiftBackVal k w.val r, shiftBackVal_lt hk w.isLt hr⟩
           epoch := ep ⟨shiftBackVal k w.val r, shiftBackVal_lt hk w.isLt hr⟩
           pending := true }]
    returnedHome := fun _ => false
    hops := r * k
    drops := 0 }

/-- Exact end-of-protocol state after all `k` rounds when `k ≤ P_cap`. -/
def expectedProbeDoneState {k : Nat} (hk : 2 ≤ k) (ep : Fin k → Nat) : ProbeRingState k :=
  { epoch := ep
    buf := fun w => forwardedPrefix hk ep w k (Nat.le_refl k)
    returnedHome := fun _ => true
    hops := k * k
    drops := 0 }

theorem finRange_take_append_step {k : Nat} :
    ∀ (m : Nat) (hm : m < k),
      (List.finRange k).take (m + 1) = (List.finRange k).take m ++ [(⟨m, hm⟩ : Fin k)] := by
  intro m hm
  have hlen : (List.finRange k).length = k := List.length_finRange
  have hget : (List.finRange k)[m]'(by omega) = (⟨m, hm⟩ : Fin k) := by simp
  rw [List.take_add_one]
  simp [hm, hget]

theorem oneProbeRound_intermediate {k : Nat} (P_cap : Nat) (hk : 2 ≤ k) (hCap : k ≤ P_cap)
    (ep : Fin k → Nat) (r : Nat) (hr : r + 1 < k) :
    ∀ (m : Nat) (_hm : m ≤ k),
      let st := run (forwardOneProbeHop P_cap hk)
        (expectedProbeRoundState hk ep r (by omega)) ((List.finRange k).take m)
      st.epoch = ep ∧
      st.returnedHome = (fun _ => false) ∧
      st.hops = r * k + m ∧
      st.drops = 0 ∧
      ∀ w : Fin k,
        st.buf w =
          (if w.val < m then
            forwardedPrefix hk ep w (r + 1) (by omega)
           else
            forwardedPrefix hk ep w r (by omega) ++
              [{ origin := ⟨shiftBackVal k w.val r, shiftBackVal_lt hk w.isLt (by omega)⟩
                 epoch := ep ⟨shiftBackVal k w.val r, shiftBackVal_lt hk w.isLt (by omega)⟩
                 pending := true }]) ++
          (if ringPredVal k w.val < m then
            [{ origin := ⟨shiftBackVal k w.val (r + 1), shiftBackVal_lt hk w.isLt hr⟩
               epoch := ep ⟨shiftBackVal k w.val (r + 1), shiftBackVal_lt hk w.isLt hr⟩
               pending := true }]
           else [])
  | 0, _ => by
    dsimp [run, expectedProbeRoundState]
    refine ⟨rfl, rfl, by omega, rfl, ?_⟩
    intro w; simp
  | m + 1, hm => by
    have hmLt : m < k := by omega
    rw [finRange_take_append_step m hmLt, run_append]
    generalize hPrev : run (forwardOneProbeHop P_cap hk)
      (expectedProbeRoundState hk ep r (by omega)) ((List.finRange k).take m) = stPrev
    have ih := oneProbeRound_intermediate P_cap hk hCap ep r hr m (by omega)
    dsimp only at ih
    rw [hPrev] at ih
    rcases ih with ⟨hEp, hRet, hHops, hDrops, hBuf⟩
    change (let st := forwardOneProbeHop P_cap hk stPrev ⟨m, hmLt⟩; _)
    dsimp only
    let u : Fin k := ⟨m, hmLt⟩
    let v : Fin k := ⟨ringSuccVal k m, (ringSuccVal_eq_mod hk hmLt).2.1⟩
    have huvNe : v ≠ u := by
      intro he; exact (ringSuccVal_eq_mod hk hmLt).2.2 (congrArg Fin.val he)
    let eCell : ProbeCell k :=
      { origin := ⟨shiftBackVal k m r, shiftBackVal_lt hk hmLt (by omega)⟩
        epoch := ep ⟨shiftBackVal k m r, shiftBackVal_lt hk hmLt (by omega)⟩
        pending := true }
    let uTail : List (ProbeCell k) :=
      if ringPredVal k m < m then
        [{ origin := ⟨shiftBackVal k m (r + 1), shiftBackVal_lt hk hmLt hr⟩
           epoch := ep ⟨shiftBackVal k m (r + 1), shiftBackVal_lt hk hmLt hr⟩
           pending := true }]
      else []
    have hBufU : stPrev.buf u = forwardedPrefix hk ep u r (by omega) ++ (eCell :: uTail) := by
      have hu := hBuf u
      have hnl : ¬ (u.val < m) := by dsimp [u]; omega
      simp only [hnl, ↓reduceIte, List.append_assoc, List.singleton_append] at hu
      exact hu
    have hSplitU : splitFirstPending (stPrev.buf u) =
        some (forwardedPrefix hk ep u r (by omega), eCell, uTail) := by
      rw [hBufU]
      exact splitFirstPending_forwardedPrefix_append hk ep u r (by omega) eCell uTail rfl
    have hPredV : ringPredVal k v.val = m := (ringPredVal_spec hk hmLt).2.2
    have hPredVNotLt : ¬ (ringPredVal k v.val < m) := by rw [hPredV]; omega
    have hBufV : stPrev.buf v =
        (if v.val < m then
          forwardedPrefix hk ep v (r + 1) (by omega)
         else
          forwardedPrefix hk ep v r (by omega) ++
            [{ origin := ⟨shiftBackVal k v.val r, shiftBackVal_lt hk v.isLt (by omega)⟩
               epoch := ep ⟨shiftBackVal k v.val r, shiftBackVal_lt hk v.isLt (by omega)⟩
               pending := true }]) := by
      have hv := hBuf v
      simp only [hPredVNotLt, ↓reduceIte, List.append_nil] at hv
      exact hv
    have hOrigEq : eCell.origin =
        ⟨shiftBackVal k v.val (r + 1), shiftBackVal_lt hk v.isLt hr⟩ := by
      apply Fin.ext
      dsimp [eCell]
      have hp := shiftBackVal_pred hk v.isLt hr
      rw [hPredV] at hp
      exact hp
    have hvNeOrig : (v == eCell.origin) = false := by
      apply beq_false_of_ne
      intro heq
      rw [hOrigEq] at heq
      have hvVal := congrArg Fin.val heq
      dsimp at hvVal
      have h0 : v.val = shiftBackVal k v.val 0 := rfl
      rw [h0] at hvVal
      have hd := shiftBackVal_inj v.isLt (by omega) hr hvVal
      omega
    have hNotAny : (stPrev.buf v).any (fun c =>
        (c.origin == eCell.origin) && (c.epoch == eCell.epoch)) = false := by
      apply Bool.eq_false_iff.mpr
      intro hany
      rcases List.any_eq_true.mp hany with ⟨c, hcMem, hcEq⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hcEq
      have hcOrig := hcEq.1
      rw [hOrigEq] at hcOrig
      rw [hBufV] at hcMem
      by_cases hvm : v.val < m
      · simp only [hvm, ↓reduceIte] at hcMem
        rcases (mem_forwardedPrefix_iff hk ep v (r + 1) (by omega) c).mp hcMem with ⟨d, hd, hce⟩
        rw [hce] at hcOrig
        have hdEq := shiftBackVal_inj v.isLt (by omega) hr (congrArg Fin.val hcOrig)
        omega
      · simp only [hvm, ↓reduceIte, List.mem_append, List.mem_singleton] at hcMem
        rcases hcMem with h1 | h2
        · rcases (mem_forwardedPrefix_iff hk ep v r (by omega) c).mp h1 with ⟨d, hd, hce⟩
          rw [hce] at hcOrig
          have hdEq := shiftBackVal_inj v.isLt (by omega) hr (congrArg Fin.val hcOrig)
          omega
        · rw [h2] at hcOrig
          have hdEq := shiftBackVal_inj v.isLt (by omega) hr (congrArg Fin.val hcOrig)
          omega
    have hLenV : (stPrev.buf v).length = r + 1 := by
      rw [hBufV]
      by_cases hvm : v.val < m
      · simp only [hvm, ↓reduceIte]
        exact forwardedPrefix_length hk ep v (r + 1) (by omega)
      · simp only [hvm, ↓reduceIte, List.length_append, List.length_singleton]
        rw [forwardedPrefix_length hk ep v r (by omega)]
    have hRoom : (stPrev.buf v).length < P_cap := by omega
    have hStep : forwardOneProbeHop P_cap hk stPrev u =
        { stPrev with
          buf := fun w =>
            if w = u then
              forwardedPrefix hk ep u r (by omega) ++ ({ eCell with pending := false } :: uTail)
            else if w = v then
              stPrev.buf v ++ [{ origin := eCell.origin, epoch := eCell.epoch, pending := true }]
            else stPrev.buf w
          hops := stPrev.hops + 1 } := by
      unfold forwardOneProbeHop
      rw [hSplitU]
      dsimp only
      have hCond1 : ((v == eCell.origin) && (stPrev.epoch v == eCell.epoch)) = false := by
        rw [hvNeOrig]; rfl
      rw [hCond1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hNotAny]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ite_true_eq hRoom _ _
    dsimp only [run]
    change (let st := forwardOneProbeHop P_cap hk stPrev u; _)
    dsimp only
    rw [hStep]
    dsimp only
    refine ⟨hEp, hRet, by omega, hDrops, ?_⟩
    intro w
    by_cases hwu : w = u
    · subst hwu
      simp only [↓reduceIte]
      have hul : u.val < m + 1 := by dsimp [u]; omega
      have hpul : (ringPredVal k m < m + 1) ↔ (ringPredVal k m < m) := by
        have hpNe : ringPredVal k m ≠ m := by
          have hp := ringPredVal_spec hk hmLt
          intro he; have := congrArg (ringSuccVal k) he
          rw [hp.2.1] at this
          exact (ringSuccVal_eq_mod hk hmLt).2.2 this.symm
        omega
      simp only [hul, ↓reduceIte]
      dsimp [forwardedPrefix, uTail, eCell, u]
      by_cases hpm : ringPredVal k m < m
      · have hpm1 : ringPredVal k m < m + 1 := hpul.mpr hpm
        rw [ite_true_eq hpm, ite_true_eq hpm1]
        simp [List.append_assoc]
      · have hpm1 : ¬ (ringPredVal k m < m + 1) := fun h => hpm (hpul.mp h)
        rw [ite_false_eq hpm, ite_false_eq hpm1]
        simp
    · by_cases hwv : w = v
      · subst hwv
        simp only [hwu, ↓reduceIte]
        have hpvLt : ringPredVal k v.val < m + 1 := by rw [hPredV]; omega
        have hvNeM : v.val ≠ m := fun he => huvNe (Fin.ext he)
        have hvmIff : (v.val < m + 1) ↔ (v.val < m) := by omega
        have heCellV : ({ origin := eCell.origin, epoch := eCell.epoch, pending := true } : ProbeCell k) =
            { origin := ⟨shiftBackVal k v.val (r + 1), shiftBackVal_lt hk v.isLt hr⟩
              epoch := ep ⟨shiftBackVal k v.val (r + 1), shiftBackVal_lt hk v.isLt hr⟩
              pending := true } := by
          have hOrigFin : (⟨shiftBackVal k m r, shiftBackVal_lt hk hmLt (by omega)⟩ : Fin k) =
              ⟨shiftBackVal k v.val (r + 1), shiftBackVal_lt hk v.isLt hr⟩ := hOrigEq
          dsimp [eCell]
          rw [hOrigFin]
        rw [hBufV, heCellV]
        simp only [hpvLt, ↓reduceIte]
        by_cases hvm : v.val < m
        · have hvm1 : v.val < m + 1 := hvmIff.mpr hvm
          simp [hvm, hvm1]
        · have hvm1 : ¬ (v.val < m + 1) := fun h => hvm (hvmIff.mp h)
          simp [hvm, hvm1]
      · simp only [hwu, hwv, ↓reduceIte]
        rw [hBuf w]
        have hwNeM : w.val ≠ m := fun he => hwu (Fin.ext he)
        have hpwNeM : ringPredVal k w.val ≠ m := by
          intro he
          apply hwv
          apply Fin.ext
          dsimp [v]
          rw [← he, (ringPredVal_spec hk w.isLt).2.1]
        have h1 : (w.val < m) ↔ (w.val < m + 1) := by omega
        have h2 : (ringPredVal k w.val < m) ↔ (ringPredVal k w.val < m + 1) := by omega
        by_cases c1 : w.val < m <;> by_cases c2 : ringPredVal k w.val < m
        · simp [c1, c2, h1.mp c1, h2.mp c2]
        · have nc2 : ¬ (ringPredVal k w.val < m + 1) := fun h => c2 (h2.mpr h)
          simp [c1, c2, h1.mp c1, nc2]
        · have nc1 : ¬ (w.val < m + 1) := fun h => c1 (h1.mpr h)
          simp [c1, c2, nc1, h2.mp c2]
        · have nc1 : ¬ (w.val < m + 1) := fun h => c1 (h1.mpr h)
          have nc2 : ¬ (ringPredVal k w.val < m + 1) := fun h => c2 (h2.mpr h)
          simp [c1, c2, nc1, nc2]

theorem oneProbeRound_step {k : Nat} (P_cap : Nat) (hk : 2 ≤ k) (hCap : k ≤ P_cap)
    (ep : Fin k → Nat) (r : Nat) (hr : r + 1 < k) :
    oneProbeRound P_cap hk (expectedProbeRoundState hk ep r (by omega)) =
      expectedProbeRoundState hk ep (r + 1) hr := by
  have htake : (List.finRange k).take k = List.finRange k :=
    List.take_of_length_le (by rw [List.length_finRange]; exact Nat.le_refl k)
  have him := oneProbeRound_intermediate P_cap hk hCap ep r hr k (Nat.le_refl k)
  dsimp only at him
  rw [htake] at him
  rcases him with ⟨hEp, hRet, hHops, hDrops, hBuf⟩
  unfold oneProbeRound
  apply probeRingState_ext hEp _ hRet _ hDrops
  · funext w
    rw [hBuf w]
    dsimp [expectedProbeRoundState]
    have hw : w.val < k := w.isLt
    have hpw : ringPredVal k w.val < k := (ringPredVal_spec hk w.isLt).1
    simp [hw, hpw]
  · change (run (forwardOneProbeHop P_cap hk)
      (expectedProbeRoundState hk ep r (by omega)) (List.finRange k)).hops = (r + 1) * k
    rw [hHops]; grind

theorem oneProbeRound_final_intermediate {k : Nat} (P_cap : Nat) (hk : 2 ≤ k)
    (ep : Fin k → Nat) :
    ∀ (m : Nat) (_hm : m ≤ k),
      let st := run (forwardOneProbeHop P_cap hk)
        (expectedProbeRoundState hk ep (k - 1) (by omega)) ((List.finRange k).take m)
      st.epoch = ep ∧
      st.hops = (k - 1) * k + m ∧
      st.drops = 0 ∧
      (∀ w : Fin k, st.returnedHome w = decide (ringPredVal k w.val < m)) ∧
      (∀ w : Fin k,
        st.buf w =
          if w.val < m then
            forwardedPrefix hk ep w k (Nat.le_refl k)
          else
            forwardedPrefix hk ep w (k - 1) (by omega) ++
              [{ origin := ⟨shiftBackVal k w.val (k - 1), shiftBackVal_lt hk w.isLt (by omega)⟩
                 epoch := ep ⟨shiftBackVal k w.val (k - 1), shiftBackVal_lt hk w.isLt (by omega)⟩
                 pending := true }])
  | 0, _ => by
    dsimp [run, expectedProbeRoundState]
    refine ⟨rfl, by omega, rfl, fun _ => rfl, fun _ => rfl⟩
  | m + 1, hm => by
    have hmLt : m < k := by omega
    rw [finRange_take_append_step m hmLt, run_append]
    generalize hPrev : run (forwardOneProbeHop P_cap hk)
      (expectedProbeRoundState hk ep (k - 1) (by omega)) ((List.finRange k).take m) = stPrev
    have ih := oneProbeRound_final_intermediate P_cap hk ep m (by omega)
    dsimp only at ih
    rw [hPrev] at ih
    rcases ih with ⟨hEp, hHops, hDrops, hRet, hBuf⟩
    let u : Fin k := ⟨m, hmLt⟩
    let v : Fin k := ⟨ringSuccVal k m, (ringSuccVal_eq_mod hk hmLt).2.1⟩
    let eCell : ProbeCell k :=
      { origin := ⟨shiftBackVal k m (k - 1), shiftBackVal_lt hk hmLt (by omega)⟩
        epoch := ep ⟨shiftBackVal k m (k - 1), shiftBackVal_lt hk hmLt (by omega)⟩
        pending := true }
    have hBufU : stPrev.buf u = forwardedPrefix hk ep u (k - 1) (by omega) ++ [eCell] := by
      have hu := hBuf u
      have hnl : ¬ (u.val < m) := by dsimp [u]; omega
      simp [hnl, eCell] at hu ⊢
      exact hu
    have hSplitU : splitFirstPending (stPrev.buf u) =
        some (forwardedPrefix hk ep u (k - 1) (by omega), eCell, []) := by
      rw [hBufU]
      exact splitFirstPending_forwardedPrefix_append hk ep u (k - 1) (by omega) eCell [] rfl
    have hvEqOrig : v = eCell.origin := by
      apply Fin.ext
      dsimp [v, eCell]
      exact (shiftBackVal_last_eq_succ hk hmLt).symm
    have hCondHome : (v == eCell.origin && (stPrev.epoch v == eCell.epoch)) = true := by
      rw [hEp, hvEqOrig]
      simp [eCell]
    have hStep : forwardOneProbeHop P_cap hk stPrev u =
        { stPrev with
          buf := fun w =>
            if w = u then forwardedPrefix hk ep u (k - 1) (by omega) ++ [{ eCell with pending := false }]
            else stPrev.buf w
          returnedHome := fun w => if w = v then true else stPrev.returnedHome w
          hops := stPrev.hops + 1 } := by
      unfold forwardOneProbeHop
      rw [hSplitU]
      dsimp only
      rw [hCondHome]
      rfl
    dsimp only [run]
    change (let st := forwardOneProbeHop P_cap hk stPrev u; _)
    dsimp only
    rw [hStep]
    dsimp only
    refine ⟨hEp, by omega, hDrops, ?_, ?_⟩
    · intro w
      by_cases hwv : w = v
      · subst hwv
        have hpv : ringPredVal k v.val < m + 1 := by
          rw [(ringPredVal_spec hk hmLt).2.2]; omega
        simp [hpv]
      · simp only [hwv, ↓reduceIte, hRet w]
        have hpNe : ringPredVal k w.val ≠ m := by
          intro he
          apply hwv
          apply Fin.ext
          dsimp [v]
          rw [← he, (ringPredVal_spec hk w.isLt).2.1]
        by_cases hlt : ringPredVal k w.val < m
        · have hlt1 : ringPredVal k w.val < m + 1 := by omega
          simp [hlt, hlt1]
        · have hlt1 : ¬ (ringPredVal k w.val < m + 1) := by omega
          simp [hlt, hlt1]
    · intro w
      by_cases hwu : w = u
      · subst hwu
        have hul : u.val < m + 1 := by dsimp [u]; omega
        have hkSplit : forwardedPrefix hk ep u k (Nat.le_refl k) =
            forwardedPrefix hk ep u (k - 1) (by omega) ++ [{ eCell with pending := false }] := by
          cases k with
          | zero => omega
          | succ km =>
            have hkm : km + 1 - 1 = km := by omega
            simp [forwardedPrefix, hkm, eCell, u]
        simp [hul, hkSplit]
      · simp only [hwu, ↓reduceIte, hBuf w]
        have hwNe : w.val ≠ m := fun he => hwu (Fin.ext he)
        by_cases hlt : w.val < m
        · have hlt1 : w.val < m + 1 := by omega
          simp [hlt, hlt1]
        · have hlt1 : ¬ (w.val < m + 1) := by omega
          simp [hlt, hlt1]

theorem oneProbeRound_final {k : Nat} (P_cap : Nat) (hk : 2 ≤ k) (ep : Fin k → Nat) :
    oneProbeRound P_cap hk (expectedProbeRoundState hk ep (k - 1) (by omega)) =
      expectedProbeDoneState hk ep := by
  have htake : (List.finRange k).take k = List.finRange k :=
    List.take_of_length_le (by rw [List.length_finRange]; exact Nat.le_refl k)
  have him := oneProbeRound_final_intermediate P_cap hk ep k (Nat.le_refl k)
  dsimp only at him
  rw [htake] at him
  rcases him with ⟨hEp, hHops, hDrops, hRet, hBuf⟩
  unfold oneProbeRound
  apply probeRingState_ext hEp _ _ _ hDrops
  · funext w
    rw [hBuf w]
    dsimp [expectedProbeDoneState]
    simp [w.isLt]
  · funext w
    rw [hRet w]
    dsimp [expectedProbeDoneState]
    simp [(ringPredVal_spec hk w.isLt).1]
  · change (run (forwardOneProbeHop P_cap hk)
      (expectedProbeRoundState hk ep (k - 1) (by omega)) (List.finRange k)).hops = k * k
    rw [hHops]
    cases k with
    | zero => omega
    | succ km => simp [Nat.succ_mul]

theorem advance_oneProbeRound_eq_expected {k : Nat} (P_cap : Nat) (hk : 2 ≤ k)
    (hCap : k ≤ P_cap) (ep : Fin k → Nat) :
    ∀ (r : Nat) (hr : r < k),
      advance (oneProbeRound P_cap hk) r (initProbeRing k ep) =
        expectedProbeRoundState hk ep r hr
  | 0, hr => by
    dsimp only [advance]
    apply probeRingState_ext (s₁ := initProbeRing k ep) (s₂ := expectedProbeRoundState hk ep 0 hr)
      rfl _ rfl (by simp [initProbeRing, expectedProbeRoundState]) rfl
    funext w
    dsimp [initProbeRing, expectedProbeRoundState, forwardedPrefix]
    have h0 : (⟨shiftBackVal k w.val 0, shiftBackVal_lt hk w.isLt hr⟩ : Fin k) = w :=
      Fin.ext rfl
    rw [h0]
  | r + 1, hr => by
    rw [advance_succ, advance_oneProbeRound_eq_expected P_cap hk hCap ep r (by omega)]
    exact oneProbeRound_step P_cap hk hCap ep r hr

/-- **Theorem 2.2 (`P_cap = 1` Negotiation Mailbox Deadlock vs `P_cap ≥ k` `k`-Round Traversal):**
    Under the unified local FIFO probe forwarding operator `forwardOneProbeHop P_cap hk` on any
    ring of `k ≥ 2` threshold participants starting from `initProbeRing k ep`:
    1. **`P_cap = 1` universal deadlock:** along **every** finite activation schedule
       `sched : List (Fin k)` of any length, `0` probes advance (`hops = 0`), every buffer remains
       locked in its initial 1-cell state, `∀ u, returnedHome u = false`, and `drops = sched.length`;
    2. **`P_cap ≥ k` exact `k`-round completion (`0` drops):** for every `P_cap ≥ k`:
       - at every round `0 ≤ r ≤ k`, every node's mailbox satisfies `(buf w).length ≤ k ≤ P_cap`
         and `drops = 0`;
       - after `k` rounds (`advance (oneProbeRound P_cap hk) k`), **all `k` probes** have returned
         home around the entire ring (`∀ u : Fin k, returnedHome u = true`), every node holds all
         `k` deduplicated `(origin, ep origin)` records, and exact `hops = k * k` (`k^2`) single-link
         forwardings were executed. -/
theorem probe_buffer_pcap_one_deadlock_vs_pcap_k_full_traversal
    (k P_cap : Nat) (hk : 2 ≤ k) (ep : Fin k → Nat) (sched : List (Fin k)) :
    (let stDead := run (forwardOneProbeHop 1 hk) (initProbeRing k ep) sched
     stDead.buf = (initProbeRing k ep).buf ∧
     stDead.hops = 0 ∧
     (∀ u : Fin k, stDead.returnedHome u = false) ∧
     stDead.drops = sched.length) ∧
    (k ≤ P_cap →
      (∀ r : Nat, r ≤ k →
        let stR := advance (oneProbeRound P_cap hk) r (initProbeRing k ep)
        stR.drops = 0 ∧ ∀ w : Fin k, (stR.buf w).length ≤ k ∧ (stR.buf w).length ≤ P_cap) ∧
      (let stDone := advance (oneProbeRound P_cap hk) k (initProbeRing k ep)
       stDone.hops = k * k ∧
       stDone.drops = 0 ∧
       (∀ u : Fin k, stDone.returnedHome u = true) ∧
       (∀ w origin : Fin k,
         (stDone.buf w).any (fun c => (c.origin == origin) && (c.epoch == ep origin)) = true))) := by
  refine ⟨?_, ?_⟩
  · suffices ∀ (s : ProbeRingState k) (xs : List (Fin k)),
        s.epoch = ep → s.buf = (initProbeRing k ep).buf →
        s.returnedHome = (fun _ => false) → s.hops = 0 →
        let s' := run (forwardOneProbeHop 1 hk) s xs
        s'.epoch = ep ∧ s'.buf = (initProbeRing k ep).buf ∧
        s'.returnedHome = (fun _ => false) ∧ s'.hops = 0 ∧ s'.drops = s.drops + xs.length by
      rcases this (initProbeRing k ep) sched rfl rfl rfl rfl with ⟨_, hb, hr, hh, hd⟩
      have hd0 : (initProbeRing k ep).drops = 0 := rfl
      rw [hd0, Nat.zero_add] at hd
      exact ⟨hb, hh, fun u => by rw [hr], hd⟩
    intro s xs
    induction xs generalizing s with
    | nil =>
      intro he hb hr hh
      exact ⟨he, hb, hr, hh, by simp [run]⟩
    | cons u rest ih =>
      intro he hb hr hh
      have hStep : forwardOneProbeHop 1 hk s u = { s with drops := s.drops + 1 } := by
        unfold forwardOneProbeHop
        have hbu : s.buf u = [{ origin := u, epoch := ep u, pending := true }] := by
          rw [hb]; rfl
        let v : Fin k := ⟨ringSuccVal k u.val, (ringSuccVal_eq_mod hk u.isLt).2.1⟩
        have hbv : s.buf v = [{ origin := v, epoch := ep v, pending := true }] := by
          rw [hb]; rfl
        have hvu : (v == u) = false :=
          beq_false_of_ne (fun h => (ringSuccVal_eq_mod hk u.isLt).2.2 (congrArg Fin.val h))
        rw [hbu]
        dsimp [splitFirstPending]
        change (if (v == u && (s.epoch v == ep u)) = true then _ else _) = _
        rw [hvu, hbv]
        simp [hvu]
      dsimp [run]
      rw [hStep]
      rcases ih { s with drops := s.drops + 1 } he hb hr hh with ⟨he', hb', hr', hh', hd'⟩
      exact ⟨he', hb', hr', hh', by dsimp at hd' ⊢; omega⟩
  · intro hCap
    have hDoneEq : advance (oneProbeRound P_cap hk) k (initProbeRing k ep) =
        expectedProbeDoneState hk ep := by
      have hkPred : (k - 1) + 1 = k := by omega
      have hAdv : advance (oneProbeRound P_cap hk) k (initProbeRing k ep) =
          advance (oneProbeRound P_cap hk) ((k - 1) + 1) (initProbeRing k ep) :=
        congrArg (fun n => advance (oneProbeRound P_cap hk) n (initProbeRing k ep)) hkPred.symm
      rw [hAdv, advance_succ,
          advance_oneProbeRound_eq_expected P_cap hk hCap ep (k - 1) (by omega)]
      exact oneProbeRound_final P_cap hk ep
    refine ⟨?_, ?_⟩
    · intro r hr
      by_cases hrLt : r < k
      · rw [advance_oneProbeRound_eq_expected P_cap hk hCap ep r hrLt]
        dsimp [expectedProbeRoundState]
        refine ⟨rfl, fun w => ?_⟩
        rw [List.length_append, List.length_singleton,
            forwardedPrefix_length hk ep w r (by omega)]
        omega
      · have hreq : r = k := by omega
        subst r
        rw [hDoneEq]
        dsimp [expectedProbeDoneState]
        refine ⟨rfl, fun w => ?_⟩
        rw [forwardedPrefix_length hk ep w k (Nat.le_refl k)]
        exact ⟨Nat.le_refl k, hCap⟩
    · dsimp only
      rw [hDoneEq]
      dsimp [expectedProbeDoneState]
      refine ⟨rfl, rfl, fun _ => rfl, ?_⟩
      intro w origin
      let d : Nat := if origin.val ≤ w.val then w.val - origin.val else w.val + k - origin.val
      have hdLt : d < k := by
        dsimp [d]; have := w.isLt; have := origin.isLt; split <;> omega
      have hShiftD : (⟨shiftBackVal k w.val d, shiftBackVal_lt hk w.isLt hdLt⟩ : Fin k) = origin := by
        apply Fin.ext
        dsimp [shiftBackVal, d]
        have := w.isLt; have := origin.isLt
        split <;> split <;> omega
      apply List.any_eq_true.mpr
      refine ⟨{ origin := origin, epoch := ep origin, pending := false }, ?_, by simp⟩
      apply (mem_forwardedPrefix_iff hk ep w k (Nat.le_refl k) _).mpr
      refine ⟨d, hdLt, ?_⟩
      simp [hShiftD]

-- ============================================================================
-- 3. Non-Commutative Causal History Monoid `⟨P, Q, S, J⟩` and Composite Fusion
-- ============================================================================

/-- Four-component integer causal history summary `⟨P, Q, S, J⟩` (`0% float`), extending
    `HistorySummary = ⟨P, Q, S⟩` from `RelayGenesisAndCausalTime.lean` with `J`:
    the **oriented order invariant of a fixed history** (`J = ∑_{i < j} (p_i * q_j - q_i * p_j)`). -/
structure CausalHistorySummary where
  P : Int
  Q : Int
  S : Int
  J : Int
  deriving DecidableEq, Repr

/-- Neutral empty-history summary `⟨0, 0, 0, 0⟩`. -/
def CausalHistorySummary.empty : CausalHistorySummary :=
  { P := 0, Q := 0, S := 0, J := 0 }

/-- Associative non-commutative monoid composition `then` (`observer/src/fabric/genesis/history.rs`):
    `P' = P₁ + P₂`, `Q' = Q₁ + Q₂`, `S' = S₁ + S₂`, `J' = J₁ + J₂ + P₁ * Q₂ - Q₁ * P₂`. -/
def CausalHistorySummary.then (h₁ h₂ : CausalHistorySummary) : CausalHistorySummary :=
  { P := h₁.P + h₂.P
    Q := h₁.Q + h₂.Q
    S := h₁.S + h₂.S
    J := h₁.J + h₂.J + h₁.P * h₂.Q - h₁.Q * h₂.P }

/-- Projection onto the symmetric `⟨P, Q, S⟩` summary from `RelayGenesisAndCausalTime.lean`. -/
def CausalHistorySummary.toHistorySummary (h : CausalHistorySummary) : HistorySummary :=
  { P := h.P, Q := h.Q, S := h.S }

/-- Ratio-spread discriminant `D = 4 * (P * Q - S^2)` (`= summaryDeficit h.toHistorySummary`). -/
def causalSummaryDeficit (h : CausalHistorySummary) : Int :=
  4 * (h.P * h.Q - h.S * h.S)

/-- Inductive binary tree of causal segments `(p, q, s)` with arbitrary parenthesization. -/
inductive CausalHistoryTree where
  | leaf (p q s : Int) : CausalHistoryTree
  | seq (t₁ t₂ : CausalHistoryTree) : CausalHistoryTree
  deriving DecidableEq, Repr

def segCausalSummary : (Int × Int × Int) → CausalHistorySummary
  | (p, q, s) => { P := p, Q := q, S := s, J := 0 }

def treeCausalSummary : CausalHistoryTree → CausalHistorySummary
  | .leaf p q s => { P := p, Q := q, S := s, J := 0 }
  | .seq t₁ t₂ => (treeCausalSummary t₁).then (treeCausalSummary t₂)

def treeSegments : CausalHistoryTree → List (Int × Int × Int)
  | .leaf p q s => [(p, q, s)]
  | .seq t₁ t₂ => treeSegments t₁ ++ treeSegments t₂

def CausalHistoryTree.reverse : CausalHistoryTree → CausalHistoryTree
  | .leaf p q s => .leaf p q s
  | .seq t₁ t₂ => .seq t₂.reverse t₁.reverse

def listCausalSummary : List (Int × Int × Int) → CausalHistorySummary
  | [] => CausalHistorySummary.empty
  | seg :: rest => (segCausalSummary seg).then (listCausalSummary rest)

def orientedPairHead (p q : Int) : List (Int × Int × Int) → Int
  | [] => 0
  | (p', q', _) :: rest => (p * q' - q * p') + orientedPairHead p q rest

/-- Direct pairwise oriented sum `∑_{i < j} (p_i * q_j - q_i * p_j)`. -/
def pairwiseOrientedJ : List (Int × Int × Int) → Int
  | [] => 0
  | (p, q, _) :: xs => orientedPairHead p q xs + pairwiseOrientedJ xs

theorem causal_then_assoc (h₁ h₂ h₃ : CausalHistorySummary) :
    (h₁.then h₂).then h₃ = h₁.then (h₂.then h₃) := by
  cases h₁; cases h₂; cases h₃
  dsimp [CausalHistorySummary.then]
  congr 1 <;> grind

theorem causal_then_empty_left (h : CausalHistorySummary) :
    CausalHistorySummary.empty.then h = h := by
  cases h; dsimp [CausalHistorySummary.empty, CausalHistorySummary.then]; congr 1 <;> omega

theorem causal_then_empty_right (h : CausalHistorySummary) :
    h.then CausalHistorySummary.empty = h := by
  cases h; dsimp [CausalHistorySummary.empty, CausalHistorySummary.then]; congr 1 <;> omega

theorem listCausalSummary_eq_foldl (xs : List (Int × Int × Int)) :
    listCausalSummary xs =
      xs.foldl (fun acc seg => acc.then (segCausalSummary seg)) CausalHistorySummary.empty := by
  suffices ∀ (acc : CausalHistorySummary) (ys : List (Int × Int × Int)),
      acc.then (listCausalSummary ys) =
        ys.foldl (fun a seg => a.then (segCausalSummary seg)) acc by
    have h := this CausalHistorySummary.empty xs
    rw [causal_then_empty_left] at h
    exact h
  intro acc ys
  induction ys generalizing acc with
  | nil => dsimp [listCausalSummary, List.foldl]; exact causal_then_empty_right acc
  | cons seg rest ih =>
    dsimp [listCausalSummary, List.foldl]
    rw [← causal_then_assoc, ih]

theorem listCausalSummary_append :
    ∀ (xs ys : List (Int × Int × Int)),
      listCausalSummary (xs ++ ys) = (listCausalSummary xs).then (listCausalSummary ys)
  | [], ys => (causal_then_empty_left (listCausalSummary ys)).symm
  | seg :: xs, ys => by
    simp only [List.cons_append, listCausalSummary, listCausalSummary_append xs ys,
               causal_then_assoc]

theorem treeCausalSummary_eq_listCausalSummary :
    ∀ (t : CausalHistoryTree), treeCausalSummary t = listCausalSummary (treeSegments t)
  | .leaf p q s => by
    dsimp [treeCausalSummary, treeSegments, listCausalSummary, segCausalSummary]
    exact (causal_then_empty_right _).symm
  | .seq t₁ t₂ => by
    simp only [treeCausalSummary, treeSegments, listCausalSummary_append,
               treeCausalSummary_eq_listCausalSummary t₁,
               treeCausalSummary_eq_listCausalSummary t₂]

theorem orientedPairHead_eq_summary (p q : Int) :
    ∀ (xs : List (Int × Int × Int)),
      orientedPairHead p q xs = p * (listCausalSummary xs).Q - q * (listCausalSummary xs).P
  | [] => by simp [orientedPairHead, listCausalSummary, CausalHistorySummary.empty]
  | (p', q', s') :: rest => by
    have ih := orientedPairHead_eq_summary p q rest
    dsimp [orientedPairHead, listCausalSummary, segCausalSummary, CausalHistorySummary.then] at ih ⊢
    grind

theorem listCausalSummary_J_eq_pairwise :
    ∀ (xs : List (Int × Int × Int)),
      (listCausalSummary xs).J = pairwiseOrientedJ xs
  | [] => rfl
  | (p, q, s) :: rest => by
    have ih := listCausalSummary_J_eq_pairwise rest
    have hh := orientedPairHead_eq_summary p q rest
    dsimp [listCausalSummary, segCausalSummary, CausalHistorySummary.then, pairwiseOrientedJ]
    rw [ih, hh]
    omega

theorem causal_then_J_commutator (h₁ h₂ : CausalHistorySummary) :
    (h₁.then h₂).J - (h₂.then h₁).J = 2 * (h₁.P * h₂.Q - h₁.Q * h₂.P) := by
  dsimp [CausalHistorySummary.then]; grind

theorem listCausalSummary_reverse :
    ∀ (xs : List (Int × Int × Int)),
      let s := listCausalSummary xs
      let sr := listCausalSummary xs.reverse
      sr.P = s.P ∧ sr.Q = s.Q ∧ sr.S = s.S ∧ sr.J = -s.J ∧
      causalSummaryDeficit sr = causalSummaryDeficit s
  | [] => by simp [listCausalSummary, CausalHistorySummary.empty, causalSummaryDeficit]
  | (p, q, s0) :: rest => by
    rcases listCausalSummary_reverse rest with ⟨hP, hQ, hS, hJ, _⟩
    simp only [List.reverse_cons, listCausalSummary_append, listCausalSummary,
               segCausalSummary, CausalHistorySummary.empty, CausalHistorySummary.then]
    refine ⟨by omega, by omega, by omega, ?_, ?_⟩
    · dsimp at hP hQ hJ ⊢
      rw [hP, hQ, hJ]; grind
    · dsimp [causalSummaryDeficit] at hP hQ hS ⊢
      rw [hP, hQ, hS]; grind

theorem palindrome_history_J_zero (xs : List (Int × Int × Int)) (hPal : xs.reverse = xs) :
    (listCausalSummary xs).J = 0 := by
  have hr := (listCausalSummary_reverse xs).2.2.2.1
  rw [hPal] at hr
  omega

/-- **Theorem 3.1a (Universal Monoid, Tree-vs-Pairwise Equivalence, Commutator, and Reversal Laws):** -/
theorem causal_history_monoid_and_reversal_laws
    (h₁ h₂ h₃ : CausalHistorySummary) (t : CausalHistoryTree) (xs : List (Int × Int × Int)) :
    ((h₁.then h₂).then h₃ = h₁.then (h₂.then h₃)) ∧
    (CausalHistorySummary.empty.then h₁ = h₁ ∧ h₁.then CausalHistorySummary.empty = h₁) ∧
    ((h₁.then h₂).toHistorySummary = addSummary h₁.toHistorySummary h₂.toHistorySummary) ∧
    (treeCausalSummary t = listCausalSummary (treeSegments t)) ∧
    ((listCausalSummary xs).J = pairwiseOrientedJ xs) ∧
    ((treeCausalSummary t).J = pairwiseOrientedJ (treeSegments t)) ∧
    ((h₁.then h₂).J - (h₂.then h₁).J = 2 * (h₁.P * h₂.Q - h₁.Q * h₂.P)) ∧
    ((listCausalSummary xs.reverse).J = -(listCausalSummary xs).J ∧
     causalSummaryDeficit (listCausalSummary xs.reverse) =
       causalSummaryDeficit (listCausalSummary xs)) ∧
    (xs.reverse = xs → (listCausalSummary xs).J = 0) := by
  rcases listCausalSummary_reverse xs with ⟨_, _, _, hJr, hDr⟩
  refine ⟨causal_then_assoc h₁ h₂ h₃,
          ⟨causal_then_empty_left h₁, causal_then_empty_right h₁⟩,
          rfl,
          treeCausalSummary_eq_listCausalSummary t,
          listCausalSummary_J_eq_pairwise xs,
          by rw [treeCausalSummary_eq_listCausalSummary t, listCausalSummary_J_eq_pairwise],
          causal_then_J_commutator h₁ h₂,
          ⟨hJr, hDr⟩,
          palindrome_history_J_zero xs⟩

-- Unit directed pole leaves, `K_forward - K_reverse`, and calibration contrasts:

inductive PoleLeaf where
  | A : PoleLeaf
  | B : PoleLeaf
  deriving DecidableEq, Repr

def poleToSegment : PoleLeaf → Int × Int × Int
  | .A => (1, 0, 0)
  | .B => (0, 1, 0)

def countPole (target : PoleLeaf) : List PoleLeaf → Nat
  | [] => 0
  | x :: xs => (if x == target then 1 else 0) + countPole target xs

/-- Ordered pairs `i < j` with `(ps[i], ps[j]) = (A, B)` (`K_forward`). -/
def countForwardAB : List PoleLeaf → Nat
  | [] => 0
  | .A :: xs => countPole .B xs + countForwardAB xs
  | .B :: xs => countForwardAB xs

/-- Ordered pairs `i < j` with `(ps[i], ps[j]) = (B, A)` (`K_reverse`). -/
def countReverseBA : List PoleLeaf → Nat
  | [] => 0
  | .A :: xs => countReverseBA xs
  | .B :: xs => countPole .A xs + countReverseBA xs

theorem pole_summary_PQ :
    ∀ (ps : List PoleLeaf),
      (listCausalSummary (ps.map poleToSegment)).P = (countPole .A ps : Int) ∧
      (listCausalSummary (ps.map poleToSegment)).Q = (countPole .B ps : Int) ∧
      (listCausalSummary (ps.map poleToSegment)).S = 0
  | [] => ⟨rfl, rfl, rfl⟩
  | p :: ps => by
    rcases pole_summary_PQ ps with ⟨hP, hQ, hS⟩
    cases p <;>
      simp [List.map_cons, poleToSegment, listCausalSummary, segCausalSummary,
            CausalHistorySummary.then, countPole, hP, hQ, hS] <;>
      omega

/-- On any sequence of unit directed leaves `A = (1,0,0)` and `B = (0,1,0)`, the oriented order
    invariant `J` equals `K_forward - K_reverse`. -/
theorem pole_list_J_eq_forward_sub_reverse :
    ∀ (ps : List PoleLeaf),
      (listCausalSummary (ps.map poleToSegment)).J =
        (countForwardAB ps : Int) - (countReverseBA ps : Int)
  | [] => rfl
  | p :: ps => by
    rcases pole_summary_PQ ps with ⟨hP, hQ, _⟩
    have ih := pole_list_J_eq_forward_sub_reverse ps
    cases p <;>
      simp [List.map_cons, poleToSegment, listCausalSummary, segCausalSummary,
            CausalHistorySummary.then, countForwardAB, countReverseBA, hP, hQ, ih] <;>
      omega

/-- Unbound primary pole-A segment `(T_A, 0, 0)`. -/
def primaryA (tA : Int) : Int × Int × Int := (tA, 0, 0)

/-- Unbound primary pole-B segment `(0, T_B, 0)`. -/
def primaryB (tB : Int) : Int × Int × Int := (0, tB, 0)

/-- Real `Forms`-born bilateral composite segment `(a^2, b^2, a * b)`. -/
def bilateralComposite (a b : Int) : Int × Int × Int := (a * a, b * b, a * b)

/-- **Theorem 3.1b (Calibration Contrasts and Honest 4-Summary Boundary `AABBA` vs `ABAAB`):**
    1. `[(9, 1, 3), (1, 9, 3)]` yields `⟨10, 10, 6, +80⟩` (`D = 256`), whereas the reversed
       sequence `[(1, 9, 3), (9, 1, 3)]` yields `⟨10, 10, 6, -80⟩` (`D = 256`);
    2. On unit directed leaves `A = (1,0,0), B = (0,1,0)`:
       `AAB ↦ J = +2`, `ABA ↦ J = 0` (palindromic cancellation), `BAA ↦ J = -2`;
       and on the composite palindrome `3:1 -> 1:3 -> 3:1`, `J = 0` while `D = 512 > 0`;
    3. **Honest boundary of the 4-component summary:** `AABBA` and `ABAAB` share the exact same
       `K_forward = 4`, `K_reverse = 2`, and `⟨P, Q, S, J⟩ = ⟨3, 2, 0, +2⟩`, yet have distinct
       share sequences and distinct `handoffTrace`s as `RelayForm TwoPrim`s (`env12`). -/
theorem causal_history_calibration_contrasts_and_boundary :
    let hFwd := listCausalSummary [(9, 1, 3), (1, 9, 3)]
    let hRev := listCausalSummary [(1, 9, 3), (9, 1, 3)]
    let sAAB := listCausalSummary ([PoleLeaf.A, .A, .B].map poleToSegment)
    let sABA := listCausalSummary ([PoleLeaf.A, .B, .A].map poleToSegment)
    let sBAA := listCausalSummary ([PoleLeaf.B, .A, .A].map poleToSegment)
    let sPalComp := listCausalSummary
      [bilateralComposite 3 1, bilateralComposite 1 3, bilateralComposite 3 1]
    let pAABBA : List PoleLeaf := [.A, .A, .B, .B, .A]
    let pABAAB : List PoleLeaf := [.A, .B, .A, .A, .B]
    let fAABBA : RelayForm TwoPrim :=
      .relay (.prim .A) (.prim .A) [.prim .B, .prim .B, .prim .A]
    let fABAAB : RelayForm TwoPrim :=
      .relay (.prim .A) (.prim .B) [.prim .A, .prim .A, .prim .B]
    hFwd = { P := 10, Q := 10, S := 6, J := 80 } ∧
    causalSummaryDeficit hFwd = 256 ∧
    hRev = { P := 10, Q := 10, S := 6, J := -80 } ∧
    causalSummaryDeficit hRev = 256 ∧
    sAAB = { P := 2, Q := 1, S := 0, J := 2 } ∧
    sABA = { P := 2, Q := 1, S := 0, J := 0 } ∧
    sBAA = { P := 2, Q := 1, S := 0, J := -2 } ∧
    sPalComp.J = 0 ∧
    causalSummaryDeficit sPalComp = 512 ∧
    0 < causalSummaryDeficit sPalComp ∧
    countForwardAB pAABBA = 4 ∧ countReverseBA pAABBA = 2 ∧
    countForwardAB pABAAB = 4 ∧ countReverseBA pABAAB = 2 ∧
    listCausalSummary (pAABBA.map poleToSegment) = { P := 3, Q := 2, S := 0, J := 2 } ∧
    listCausalSummary (pABAAB.map poleToSegment) = { P := 3, Q := 2, S := 0, J := 2 } ∧
    pAABBA ≠ pABAAB ∧
    handoffTrace env12 fAABBA ≠ handoffTrace env12 fABAAB := by
  decide

theorem replicate_bilateralComposite_summary (a b : Int) :
    ∀ m : Nat,
      listCausalSummary (List.replicate m (bilateralComposite a b)) =
        { P := (m : Int) * (a * a)
          Q := (m : Int) * (b * b)
          S := (m : Int) * (a * b)
          J := 0 }
  | 0 => by simp [listCausalSummary, CausalHistorySummary.empty]
  | m + 1 => by
    rw [List.replicate_succ, listCausalSummary, replicate_bilateralComposite_summary a b m]
    dsimp [segCausalSummary, bilateralComposite, CausalHistorySummary.then]
    congr 1 <;> grind

/-- **Theorem 3.2 (Unbound Primary Steps vs Born Bilateral Composite Form, `∀ T_A, T_B > 0`, `∀ m`):**
    1. Two separate primary steps `[primaryA T_A, primaryB T_B]` (`0 < T_A`, `0 < T_B`) yield
       `S = 0`, `J = T_A * T_B > 0`, and strictly positive ratio-spread discriminant
       `D = 4 * T_A * T_B > 0`;
    2. Once fused into a born bilateral composite share `bilateralComposite a b = (a^2, b^2, a*b)`,
       its `m`-fold uniform repetition `List.replicate m (bilateralComposite a b)` satisfies
       `D = 0` and `J = 0` for **every** `m : Nat` and **every** `a, b : Int`. -/
theorem unbound_primary_steps_vs_born_bilateral_composite
    (tA tB : Nat) (htA : 0 < tA) (htB : 0 < tB) (a b : Int) (m : Nat) :
    let sUnbound := listCausalSummary [primaryA (tA : Int), primaryB (tB : Int)]
    let sBornRep := listCausalSummary (List.replicate m (bilateralComposite a b))
    sUnbound.P = (tA : Int) ∧
    sUnbound.Q = (tB : Int) ∧
    sUnbound.S = 0 ∧
    sUnbound.J = (tA : Int) * (tB : Int) ∧
    causalSummaryDeficit sUnbound = 4 * (tA : Int) * (tB : Int) ∧
    0 < causalSummaryDeficit sUnbound ∧
    sBornRep =
      { P := (m : Int) * (a * a)
        Q := (m : Int) * (b * b)
        S := (m : Int) * (a * b)
        J := 0 } ∧
    causalSummaryDeficit sBornRep = 0 ∧
    sBornRep.J = 0 := by
  dsimp only
  have hRep := replicate_bilateralComposite_summary a b m
  have hPosProd : 0 < (tA : Int) * (tB : Int) :=
    Int.mul_pos (by omega) (by omega)
  have hDefUnbound : causalSummaryDeficit (listCausalSummary [primaryA (tA : Int), primaryB (tB : Int)]) =
      4 * (tA : Int) * (tB : Int) := by
    dsimp [listCausalSummary, primaryA, primaryB, segCausalSummary,
           CausalHistorySummary.empty, CausalHistorySummary.then, causalSummaryDeficit]
    grind
  refine ⟨?_, ?_, ?_, ?_, hDefUnbound, ?_, hRep, ?_, ?_⟩
  · simp [listCausalSummary, primaryA, primaryB, segCausalSummary,
          CausalHistorySummary.empty, CausalHistorySummary.then]
  · simp [listCausalSummary, primaryA, primaryB, segCausalSummary,
          CausalHistorySummary.empty, CausalHistorySummary.then]
  · simp [listCausalSummary, primaryA, primaryB, segCausalSummary,
          CausalHistorySummary.empty, CausalHistorySummary.then]
  · dsimp [listCausalSummary, primaryA, primaryB, segCausalSummary,
           CausalHistorySummary.empty, CausalHistorySummary.then]
    grind
  · rw [hDefUnbound]
    have h4 : 4 * (tA : Int) * (tB : Int) = 4 * ((tA : Int) * (tB : Int)) := by grind
    rw [h4]; omega
  · rw [hRep]
    dsimp [causalSummaryDeficit]
    grind
  · rw [hRep]

-- ============================================================================
-- 4. Exact Memory Break-Even Threshold `E(n) = n * (w₀ - w₁) - C`
-- ============================================================================

/-- Net accumulated causal-work savings after `n` cycles:
    `E(n) = n * (w₀ - w₁) - C`, where `w₀` is the per-cycle causal work without the stored
    composite form, `w₁` is the per-cycle work with the stored form, and `C` is the initial cost
    of growing and recording the form. -/
def netCausalSavings (w₀ w₁ C : Int) (n : Nat) : Int :=
  (n : Int) * (w₀ - w₁) - C

/-- Exact integer break-even repetition threshold `⌊C / (w₀ - w₁)⌋ + 1`. -/
def breakEvenN (w₀ w₁ C : Nat) : Nat :=
  C / (w₀ - w₁) + 1

theorem netCausalSavings_strict_mono_int (w₀ w₁ C : Int) (hw : w₁ < w₀)
    {n₁ n₂ : Nat} (hLt : n₁ < n₂) :
    netCausalSavings w₀ w₁ C n₁ < netCausalSavings w₀ w₁ C n₂ := by
  unfold netCausalSavings
  have hDiffPos : 0 < ((n₂ : Int) - (n₁ : Int)) * (w₀ - w₁) :=
    Int.mul_pos (by omega) (by omega)
  have hId : (n₂ : Int) * (w₀ - w₁) - (n₁ : Int) * (w₀ - w₁) =
      ((n₂ : Int) - (n₁ : Int)) * (w₀ - w₁) := by grind
  omega

/-- **Theorem 4 (`∀ w₀, w₁, C, n, n₁, n₂ : Nat` with `w₁ < w₀`, Exact Memory Payoff Law):**
    1. Total work decomposition `(n : Int) * w₀ - (C + n * w₁) = E(n)` and `E(0) = -C ≤ 0`;
    2. Strict monotonicity `n₁ < n₂ → E(n₁) < E(n₂)`;
    3. Exact break-even threshold equivalence:
       `0 < E(n) ↔ breakEvenN w₀ w₁ C ≤ n`
       (equivalently `E(n) ≤ 0 ↔ n < breakEvenN w₀ w₁ C`), with
       `1 ≤ E(breakEvenN w₀ w₁ C) ≤ w₀ - w₁`. -/
theorem memory_payoff_strict_monotone_and_exact_break_even
    (w₀ w₁ C n n₁ n₂ : Nat) (hw : w₁ < w₀) :
    let E := fun k : Nat => netCausalSavings (w₀ : Int) (w₁ : Int) (C : Int) k
    let nStar := breakEvenN w₀ w₁ C
    ((n : Int) * (w₀ : Int) - ((C : Int) + (n : Int) * (w₁ : Int)) = E n) ∧
    (E 0 = -(C : Int) ∧ E 0 ≤ 0) ∧
    (n₁ < n₂ → E n₁ < E n₂) ∧
    (0 < E n ↔ nStar ≤ n) ∧
    (E n ≤ 0 ↔ n < nStar) ∧
    (1 ≤ E nStar ∧ E nStar ≤ (w₀ : Int) - (w₁ : Int)) := by
  dsimp only
  have hwInt : (w₁ : Int) < (w₀ : Int) := by omega
  let Δ : Nat := w₀ - w₁
  have hΔPos : 0 < Δ := by omega
  have hΔCast : (Δ : Int) = (w₀ : Int) - (w₁ : Int) := by dsimp [Δ]; omega
  let q : Nat := C / Δ
  let r : Nat := C % Δ
  have hDivMod : Δ * q + r = C := Nat.div_add_mod C Δ
  have hrLt : r < Δ := Nat.mod_lt C hΔPos
  have hAtQ : netCausalSavings (w₀ : Int) (w₁ : Int) (C : Int) q = -(r : Int) := by
    unfold netCausalSavings
    rw [← hΔCast]
    have hmul : (q : Int) * (Δ : Int) = ((Δ * q : Nat) : Int) := by
      rw [Nat.mul_comm]; exact (Int.natCast_mul q Δ).symm
    rw [hmul]
    omega
  have hAtNStar : netCausalSavings (w₀ : Int) (w₁ : Int) (C : Int) (q + 1) =
      (Δ : Int) - (r : Int) := by
    unfold netCausalSavings
    rw [← hΔCast]
    have hmul : ((q + 1 : Nat) : Int) * (Δ : Int) = (q : Int) * (Δ : Int) + (Δ : Int) := by
      have hc : ((q + 1 : Nat) : Int) = (q : Int) + 1 := by omega
      rw [hc]; grind
    have hmulQ : (q : Int) * (Δ : Int) = ((Δ * q : Nat) : Int) := by
      rw [Nat.mul_comm]; exact (Int.natCast_mul q Δ).symm
    rw [hmul, hmulQ]
    omega
  have hNStarEq : breakEvenN w₀ w₁ C = q + 1 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold netCausalSavings; grind
  · unfold netCausalSavings; exact ⟨by simp, by omega⟩
  · intro h12
    exact netCausalSavings_strict_mono_int (w₀ : Int) (w₁ : Int) (C : Int) hwInt h12
  · rw [hNStarEq]
    constructor
    · intro hPos
      by_cases hge : q + 1 ≤ n
      · exact hge
      · exfalso
        by_cases hnq : n = q
        · subst hnq; rw [hAtQ] at hPos; omega
        · have hlt : n < q := by omega
          have hltE := netCausalSavings_strict_mono_int (w₀ : Int) (w₁ : Int) (C : Int) hwInt hlt
          rw [hAtQ] at hltE
          omega
    · intro hge
      by_cases heq : n = q + 1
      · subst heq; rw [hAtNStar]; omega
      · have hgt : q + 1 < n := by omega
        have hltE := netCausalSavings_strict_mono_int (w₀ : Int) (w₁ : Int) (C : Int) hwInt hgt
        rw [hAtNStar] at hltE
        omega
  · rw [hNStarEq]
    constructor
    · intro hLe0
      by_cases hlt : n < q + 1
      · exact hlt
      · exfalso
        by_cases heq : n = q + 1
        · subst heq; rw [hAtNStar] at hLe0; omega
        · have hgt : q + 1 < n := by omega
          have hltE := netCausalSavings_strict_mono_int (w₀ : Int) (w₁ : Int) (C : Int) hwInt hgt
          rw [hAtNStar] at hltE
          omega
    · intro hlt
      by_cases heq : n = q
      · subst heq; rw [hAtQ]; omega
      · have hltQ : n < q := by omega
        have hltE := netCausalSavings_strict_mono_int (w₀ : Int) (w₁ : Int) (C : Int) hwInt hltQ
        rw [hAtQ] at hltE
        omega
  · rw [hNStarEq, hAtNStar, hΔCast]
    exact ⟨by omega, by omega⟩

end Distinguishability
