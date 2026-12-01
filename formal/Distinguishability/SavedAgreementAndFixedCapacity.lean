import Distinguishability.CollectiveTransitionAndHistoryMonoid

namespace Distinguishability

/-!
# Saved Agreement Continuation, Individual Participant Epochs, and Fixed Four-Attribute Capacity

This 33rd module of `Distinguishability` formalizes the mathematical structure and boundaries of the
`GENESIS III.5` stage (`0` external packages, `0%` floating-point arithmetic, pure Lean 4 kernel
verification):

1. **Methodological Non-Tautology and Model-Boundary Rules:**
   - **No baked-in cost savings:** `EssentialRelationsIntact` and `stepSavedContour` define pure
     structural preconditions and state transitions without hardcoding numeric cost constants
     (`w₁ < w₀` or `coord = 0` are **never** built into definitions). In Section 3.4, per-cycle
     work parameters `w₀, w₁`, setup work `C`, and commitment/work pairs `(N₁, W₁), (N₂, W₂)` enter
     as explicit free variables: we prove **both** the conditional break-even equivalence under
     `w₁ < w₀` and the negative non-payoff bound under `w₀ ≤ w₁`. Whether a concrete dynamical
     regime realizes `w₁ < w₀` is an empirical measurement question for `pm`, not a Lean postulate.
   - **Abstract formal transition vs Rust implementation:** the theorems below establish properties
     of the abstract mathematical transition operators defined in this file (`indivEscrowEdgeOk`,
     `FourAttrBerthPool`, `EssentialRelationsIntact`, `stepSavedContour`). They do **not** claim
     full code-level equivalence with the Rust implementation in `pm`
     (`src/genesis/{collective,birth,vessel}.rs`).

2. **Individual Participant Epochs in Collective Transitions (`Section 1`):**
   - `indivEscrowEdgeOk`, `isIndivConfirmedEscrowCycleBool`, and
     `applyIndivConfirmedCollectiveShift` generalize module 32 from a shared contour epoch `e₀` to
     **individual per-participant epochs** `epoch : Fin B → Nat` verified pairwise along each link
     (`lockedSucc b = some (nxt, epoch nxt)` and `lockedPred nxt = some (b, epoch b)` in
     `CommittedEscrow`);
   - `heterogeneous_epochs_confirmed_witness` exhibits a 3-ring with distinct individual epochs
     `(3, 0, 11)` accepted by the individual-epoch primitive while rejected by uniform-epoch check;
   - `indiv_confirmed_shift_rotation_safety_and_replay_immunity` proves leaderless rotation
     invariance (`rotateList r cyc`), exact berth conservation `countAt loc' v = countAt loc v`,
     atomic individual increment `epoch' b = epoch b + 1` on `b ∈ cyc`, and permanent invalidation
     of stale `(participant, oldEpoch)` confirmations across all future epoch-monotone states.

3. **Four-Attribute Unique Physical Berth Model `C_total(t) = C_init` (`Section 2`):**
   - `FourAttrBerthPool` separates each physical berth `u : Fin C_init`, its immutable primary form
     `primaryHome : Fin C_init → Fin P`, its total organizational owner
     `orgOwner : Fin C_init → Fin V` (ruling out double ownership between parent and nested forms),
     and its seated carrier `resident : Fin C_init → Option (Fin K)`;
   - `four_attr_budget_conservation_and_dissolution_reversibility` and
     `stack_birth_pop_intrinsic_reversibility` prove exact conservation
     `∑_{v : Fin V} physCap orgOwner v = C_init` across composite birth, arbitrary multi-level
     nesting, and cascade dissolution, immutable primary contact capacity `primaryCap`, and exact
     reversibility both relative to saved parent owners and intrinsically via per-berth return
     stacks (`StackBerthPool`, requiring no external `priorOwner` argument);
   - `saturated_birth_requires_joint_carrier_participation` proves that under full saturation of
     all `C_init` berths (with `≤ 1` berth per carrier), if a composite requires `≥ 1` berth from
     shares occupied by non-participating carriers without reassigning berths under non-participants
     (in particular, any single carrier acting unilaterally to form a multi-share composite
     `<s₁, s₂, ...>` with `s₁ ≠ s₂`), **no** admissible non-evicting ownership transfer exists
     (`2 ≤ countFin birthingCarrier` is necessary);
   - `fixed_capacity_saturated_zero_single_move_with_composites` proves that at `C_total(t) = C_init`
     under full occupancy, `movedCount ≤ 1 → placement' = placement` holds both on physical berths
     and on organizational vessels regardless of the presence of composite forms.

4. **Saved Agreement Correctness, Safety, Causal Locality, and Conditional Efficiency (`Section 3`):**
   - `saved_contour_step_correctness_safety_and_periodicity`: while `EssentialRelationsIntact`
     holds (verifying closed links, owner & carrier identity `expectedResident == resident`, and
     coherent readiness/phase), `stepSavedContour` preserves carrier-seat multiplicities, `C_init`
     capacities, and `EssentialRelationsIntact` for all `m : Nat`, returning every carrier
     (`resident`) to its initial physical berth after `k = contour.length` steps while advancing
     `syncPhase` by `+ k`;
   - `saved_agreement_essential_vs_nonessential_contacts`: external contacts via `primaryHome u`
     that leave essential contour fields untouched preserve `EssentialRelationsIntact`, whereas
     perturbing any essential field on `u₀ ∈ contour` (including either vacating `resident := none`
     or substituting a different carrier `newRes ≠ oldRes`) falsifies `EssentialRelationsIntact`
     and blocks unconfirmed shift;
   - `saved_agreement_causal_locality_of_recoordination`: across arbitrarily many pairwise
     berth-disjoint saved periods, a perturbation supported on `touched` invalidates at most
     `countFin touched` contours (`≤ 1` invalidated contour for a single-berth change) while
     leaving all causally disjoint contours valid without re-coordination;
   - `conditional_efficiency_criterion_and_break_even_bridge`: connects positive-budget integer
     commitment efficiency `effLt N₁ W₁ N₂ W₂` (`0 < W₁ ∧ 0 < W₂ ∧ N₁ * W₂ < N₂ * W₁`,
     representing `N₁ / W₁ < N₂ / W₂`) to `E(n) = n * (w₀ - w₁) - C` and
     `breakEvenN w₀ w₁ C = C / (w₀ - w₁) + 1` conditionally on `w₁ < w₀` (`0 < C ∨ 0 < w₁`),
     alongside the negative counterpart `w₀ ≤ w₁ → ¬ effLt`.
-/

-- ============================================================================
-- 1. Individual Participant Epochs in Collective Transitions
-- ============================================================================

/-- Pairwise individual-epoch lock verification on directed edge `cur → nxt`:
    each participant `b : Fin B` carries its own independent `epoch : Nat`, and the lock pair must
    match `(nxt, (st.nodes nxt).epoch)` forward and `(cur, (st.nodes cur).epoch)` backward in
    `CommittedEscrow`. -/
def indivEscrowEdgeOk {V B : Nat} (st : CollectiveWorld V B) (cur nxt : Fin B) : Bool :=
  let nc := st.nodes cur
  let nn := st.nodes nxt
  (nc.phase == .CommittedEscrow) &&
  nc.mutuallyCommitted &&
  (nc.lockedSucc == some (nxt, nn.epoch)) &&
  (nn.lockedPred == some (cur, nc.epoch)) &&
  (nc.target == some nn.loc) &&
  (nc.loc != nn.loc)

/-- Whole-contour confirmation check with **individual participant epochs** across a simple closed
    cycle `cyc` of length `k ≥ 2`. -/
def isIndivConfirmedEscrowCycleBool {V B : Nat}
    (st : CollectiveWorld V B) (cyc : List (Fin B)) : Bool :=
  match cyc with
  | [] => false
  | [_] => false
  | b₀ :: b₁ :: rest =>
    let full := b₀ :: b₁ :: rest
    decide full.Nodup &&
    (List.finRange full.length).all (fun idx =>
      indivEscrowEdgeOk st (full[idx.val]'idx.isLt)
        (full[(idx.val + 1) % full.length]'(Nat.mod_lt _ (by simp [full]))))

/-- **Indivisible Composite Transition Primitive with Individual Participant Epochs:**
    when `isIndivConfirmedEscrowCycleBool st cyc = true`, shifts every `b ∈ cyc` by one vessel
    along `cyc`, increments each participant's own `epoch` by `+1`, and clears its negotiation
    locks/phase, leaving all `b ∉ cyc` unchanged. -/
def applyIndivConfirmedCollectiveShift {V B : Nat}
    (st : CollectiveWorld V B) (cyc : List (Fin B)) : CollectiveWorld V B :=
  if isIndivConfirmedEscrowCycleBool st cyc then
    { cap := st.cap, nodes := shiftedEscrowNodes st cyc }
  else
    st

theorem escrowEdgeOk_implies_indivEscrowEdgeOk {V B : Nat}
    (st : CollectiveWorld V B) (e₀ : Nat) (cur nxt : Fin B)
    (h : escrowEdgeOk st e₀ cur nxt = true) :
    indivEscrowEdgeOk st cur nxt = true := by
  unfold escrowEdgeOk at h
  unfold indivEscrowEdgeOk
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hp, hmc⟩, hec⟩, hen⟩, hls⟩, hlp⟩, htg⟩, hloc⟩
  rw [hec, hen]
  exact ⟨⟨⟨⟨⟨hp, hmc⟩, hls⟩, hlp⟩, htg⟩, hloc⟩

/-- Every cycle accepted under module 32's uniform-epoch check is accepted identically under the
    individual-epoch check, with the exact same resulting world state. -/
theorem uniform_escrow_implies_indiv_escrow {V B : Nat}
    (st : CollectiveWorld V B) (cyc : List (Fin B))
    (hUni : isConfirmedEscrowCycleBool st cyc = true) :
    isIndivConfirmedEscrowCycleBool st cyc = true ∧
    applyIndivConfirmedCollectiveShift st cyc = applyConfirmedCollectiveShift st cyc := by
  have hIndiv : isIndivConfirmedEscrowCycleBool st cyc = true := by
    cases cyc with
    | nil => simp [isConfirmedEscrowCycleBool] at hUni
    | cons b₀ rest =>
      cases rest with
      | nil => simp [isConfirmedEscrowCycleBool] at hUni
      | cons b₁ tail =>
        unfold isConfirmedEscrowCycleBool at hUni
        unfold isIndivConfirmedEscrowCycleBool
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hUni ⊢
        refine ⟨hUni.1, ?_⟩
        intro idx hmem
        exact escrowEdgeOk_implies_indivEscrowEdgeOk st (st.nodes b₀).epoch _ _ (hUni.2 idx hmem)
  refine ⟨hIndiv, ?_⟩
  unfold applyIndivConfirmedCollectiveShift applyConfirmedCollectiveShift
  rw [hIndiv, hUni]

/-- Explicit 3-ring witness with pairwise distinct individual epochs `(3, 0, 11)`:
    `isIndivConfirmedEscrowCycleBool = true` while uniform `isConfirmedEscrowCycleBool = false`,
    and `applyIndivConfirmedCollectiveShift` advances the epochs individually to `(4, 1, 12)`. -/
def heteroEpochDemoWorld : CollectiveWorld 3 3 where
  cap := fun _ => 1
  nodes := fun b =>
    match b.val with
    | 0 =>
      { loc := ⟨0, by decide⟩
        phase := .CommittedEscrow
        mutuallyCommitted := true
        epoch := 3
        target := some ⟨1, by decide⟩
        lockedSucc := some (⟨1, by decide⟩, 0)
        lockedPred := some (⟨2, by decide⟩, 11) }
    | 1 =>
      { loc := ⟨1, by decide⟩
        phase := .CommittedEscrow
        mutuallyCommitted := true
        epoch := 0
        target := some ⟨2, by decide⟩
        lockedSucc := some (⟨2, by decide⟩, 11)
        lockedPred := some (⟨0, by decide⟩, 3) }
    | _ =>
      { loc := ⟨2, by decide⟩
        phase := .CommittedEscrow
        mutuallyCommitted := true
        epoch := 11
        target := some ⟨0, by decide⟩
        lockedSucc := some (⟨0, by decide⟩, 3)
        lockedPred := some (⟨1, by decide⟩, 0) }

theorem heterogeneous_epochs_confirmed_witness :
    let cyc : List (Fin 3) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]
    let st' := applyIndivConfirmedCollectiveShift heteroEpochDemoWorld cyc
    isIndivConfirmedEscrowCycleBool heteroEpochDemoWorld cyc = true ∧
    isConfirmedEscrowCycleBool heteroEpochDemoWorld cyc = false ∧
    (st'.nodes ⟨0, by decide⟩).epoch = 4 ∧
    (st'.nodes ⟨1, by decide⟩).epoch = 1 ∧
    (st'.nodes ⟨2, by decide⟩).epoch = 12 ∧
    (st'.nodes ⟨0, by decide⟩).loc = ⟨1, by decide⟩ ∧
    (st'.nodes ⟨1, by decide⟩).loc = ⟨2, by decide⟩ ∧
    (st'.nodes ⟨2, by decide⟩).loc = ⟨0, by decide⟩ := by
  decide

theorem isIndivConfirmedEscrowCycleBool_rotateOne {V B : Nat}
    (st : CollectiveWorld V B) (cyc : List (Fin B)) :
    isIndivConfirmedEscrowCycleBool st (rotateOne cyc) =
      isIndivConfirmedEscrowCycleBool st cyc := by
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
      have hUnfoldRot : isIndivConfirmedEscrowCycleBool st rot =
          (decide rot.Nodup &&
            (List.finRange rot.length).all (fun idx =>
              indivEscrowEdgeOk st (rot[idx.val]'idx.isLt)
                (rot[(idx.val + 1) % rot.length]'(Nat.mod_lt _ (by rw [hlenRot]; omega))))) := by
        cases tail with
        | nil => rfl
        | cons _ _ => rfl
      have hUnfoldFull : isIndivConfirmedEscrowCycleBool st full =
          (decide full.Nodup &&
            (List.finRange full.length).all (fun idx =>
              indivEscrowEdgeOk st (full[idx.val]'idx.isLt)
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
                _ = (j + full.length) % full.length :=
                      congrArg (· % full.length) (by omega)
                _ = j := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj2]
          rw [← hback]
          exact rotateList_nodup (rot.length - 1) rot hndRot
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
            _ = (idx.val + full.length) % full.length :=
                  congrArg (· % full.length) (by omega)
            _ = idx.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt idx.isLt]
        have hcurEq : rot[rVal]'hrLt = full[idx.val]'idx.isLt := by
          rw [getElem_rotateOne full rVal hrLt]
          exact getElem_congr_idx full hm1 _ idx.isLt
        have hnxtEq : rot[(rVal + 1) % rot.length]'(Nat.mod_lt _ (by rw [hlenRot]; omega)) =
            full[(idx.val + 1) % full.length]'(Nat.mod_lt _ (by omega)) := by
          rw [getElem_rotateOne full]
          apply getElem_congr_idx full
          rw [hlenRot, hm1]
        rw [hcurEq, hnxtEq] at hr
        exact hr
      · rintro ⟨hndFull, hallFull⟩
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
        rw [hcurEq, hnxtEq]
        exact hf

theorem isIndivConfirmedEscrowCycleBool_rotateList {V B : Nat}
    (st : CollectiveWorld V B) :
    ∀ (r : Nat) (cyc : List (Fin B)),
      isIndivConfirmedEscrowCycleBool st (rotateList r cyc) =
        isIndivConfirmedEscrowCycleBool st cyc
  | 0, _ => rfl
  | r + 1, cyc => by
    unfold rotateList
    rw [advance_succ]
    change isIndivConfirmedEscrowCycleBool st (rotateOne (rotateList r cyc)) = _
    rw [isIndivConfirmedEscrowCycleBool_rotateOne,
        isIndivConfirmedEscrowCycleBool_rotateList st r cyc]

theorem applyIndivConfirmedCollectiveShift_of_false {V B : Nat}
    (st : CollectiveWorld V B) (cyc : List (Fin B))
    (hf : isIndivConfirmedEscrowCycleBool st cyc = false) :
    applyIndivConfirmedCollectiveShift st cyc = st := by
  unfold applyIndivConfirmedCollectiveShift
  rw [hf]
  rfl

/-- **Theorem 1 (Individual-Epoch Collective Transition: Leaderless Rotation Invariance, Berth
    Occupancy Conservation, and Stale-Confirmation Replay Immunity):**
    For any world `st : CollectiveWorld V B` with arbitrary individual epochs
    `(st.nodes b).epoch : Nat` and any candidate cycle `cyc : List (Fin B)`:
    1. **Leaderless rotation invariance:** for all `r : Nat`,
       `isIndivConfirmedEscrowCycleBool st (rotateList r cyc) = isIndivConfirmedEscrowCycleBool st cyc`
       and `applyIndivConfirmedCollectiveShift st (rotateList r cyc) = applyIndivConfirmedCollectiveShift st cyc`;
    2. **Exact berth conservation (`countAt loc' v = countAt loc v ≤ cap v`):** for every `v : Fin V`,
       `countAt (worldLoc (applyIndivConfirmedCollectiveShift st cyc)) v = countAt (worldLoc st) v`,
       preserving `∀ v, countAt (worldLoc st') v ≤ st.cap v`;
    3. **Individual `+1` epoch step and replay impossibility:** whenever
       `isIndivConfirmedEscrowCycleBool st cyc = true`, `st' := applyIndivConfirmedCollectiveShift st cyc`
       moves every `b ∈ cyc` to `(st.nodes (cycleShift cyc b)).loc ≠ (st.nodes b).loc`, increments
       `(st'.nodes b).epoch = (st.nodes b).epoch + 1`, resets `phase = .Idle`, leaves every
       `b ∉ cyc` untouched (`st'.nodes b = st.nodes b`), blocks immediate re-execution under every
       rotation `r : Nat`, and across **every** future epoch-monotone state `st₂`
       (`∀ b, (st'.nodes b).epoch ≤ (st₂.nodes b).epoch`):
       - `(st.nodes b).epoch < (st₂.nodes b).epoch` for all `b ∈ cyc`;
       - no confirmed edge `indivEscrowEdgeOk st₂ u w = true` (even on an intersecting contour!) can
         ever carry a stale pre-shift lock `(w, (st.nodes w).epoch)` for `w ∈ cyc` or
         `(u, (st.nodes u).epoch)` for `u ∈ cyc`. -/
theorem indiv_confirmed_shift_rotation_safety_and_replay_immunity {V B : Nat}
    (st : CollectiveWorld V B) (cyc : List (Fin B)) :
    (∀ r : Nat,
      isIndivConfirmedEscrowCycleBool st (rotateList r cyc) =
        isIndivConfirmedEscrowCycleBool st cyc ∧
      applyIndivConfirmedCollectiveShift st (rotateList r cyc) =
        applyIndivConfirmedCollectiveShift st cyc) ∧
    (∀ v : Fin V,
      countAt (worldLoc (applyIndivConfirmedCollectiveShift st cyc)) v =
        countAt (worldLoc st) v) ∧
    ((∀ v : Fin V, countAt (worldLoc st) v ≤ st.cap v) →
      ∀ v : Fin V, countAt (worldLoc (applyIndivConfirmedCollectiveShift st cyc)) v ≤ st.cap v) ∧
    (isIndivConfirmedEscrowCycleBool st cyc = true →
      let st' := applyIndivConfirmedCollectiveShift st cyc
      (∀ b ∈ cyc,
        (st'.nodes b).loc = (st.nodes (cycleShift cyc b)).loc ∧
        (st'.nodes b).loc ≠ (st.nodes b).loc ∧
        (st'.nodes b).epoch = (st.nodes b).epoch + 1 ∧
        (st'.nodes b).phase = .Idle ∧
        (st'.nodes b).lockedSucc = none ∧
        (st'.nodes b).lockedPred = none) ∧
      (∀ b : Fin B, b ∉ cyc → st'.nodes b = st.nodes b) ∧
      (∀ r : Nat,
        isIndivConfirmedEscrowCycleBool st' (rotateList r cyc) = false ∧
        applyIndivConfirmedCollectiveShift st' (rotateList r cyc) = st') ∧
      (∀ (st₂ : CollectiveWorld V B),
        (∀ b : Fin B, (st'.nodes b).epoch ≤ (st₂.nodes b).epoch) →
        (∀ b ∈ cyc, (st.nodes b).epoch < (st₂.nodes b).epoch) ∧
        (∀ (u w : Fin B), w ∈ cyc → indivEscrowEdgeOk st₂ u w = true →
          (st₂.nodes u).lockedSucc ≠ some (w, (st.nodes w).epoch)) ∧
        (∀ (u w : Fin B), u ∈ cyc → indivEscrowEdgeOk st₂ u w = true →
          (st₂.nodes w).lockedPred ≠ some (u, (st.nodes u).epoch)))) := by
  have hNdOfOk : isIndivConfirmedEscrowCycleBool st cyc = true → cyc.Nodup := by
    cases cyc with
    | nil => intro h; simp [isIndivConfirmedEscrowCycleBool] at h
    | cons b₀ rest =>
      cases rest with
      | nil => intro h; simp [isIndivConfirmedEscrowCycleBool] at h
      | cons b₁ tail =>
        intro h
        unfold isIndivConfirmedEscrowCycleBool at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.1
  have hRot : ∀ r : Nat,
      isIndivConfirmedEscrowCycleBool st (rotateList r cyc) =
        isIndivConfirmedEscrowCycleBool st cyc ∧
      applyIndivConfirmedCollectiveShift st (rotateList r cyc) =
        applyIndivConfirmedCollectiveShift st cyc := by
    intro r
    have hc := isIndivConfirmedEscrowCycleBool_rotateList st r cyc
    refine ⟨hc, ?_⟩
    unfold applyIndivConfirmedCollectiveShift
    rw [hc]
    cases hok : isIndivConfirmedEscrowCycleBool st cyc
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
      countAt (worldLoc (applyIndivConfirmedCollectiveShift st cyc)) v =
        countAt (worldLoc st) v := by
    intro v
    unfold applyIndivConfirmedCollectiveShift
    cases hok : isIndivConfirmedEscrowCycleBool st cyc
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
  refine ⟨hRot, hCountEq, fun hCap v => by rw [hCountEq v]; exact hCap v, ?_⟩
  intro hok
  dsimp only
  generalize hSt' : applyIndivConfirmedCollectiveShift st cyc = st'
  have hnd := hNdOfOk hok
  have hMoved : ∀ b ∈ cyc,
      (st'.nodes b).loc = (st.nodes (cycleShift cyc b)).loc ∧
      (st'.nodes b).loc ≠ (st.nodes b).loc ∧
      (st'.nodes b).epoch = (st.nodes b).epoch + 1 ∧
      (st'.nodes b).phase = .Idle ∧
      (st'.nodes b).lockedSucc = none ∧
      (st'.nodes b).lockedPred = none := by
    intro b hb
    have hst' : st'.nodes b =
        { loc := (st.nodes (cycleShift cyc b)).loc, phase := .Idle,
          mutuallyCommitted := false, epoch := (st.nodes b).epoch + 1,
          target := none, lockedSucc := none, lockedPred := none } := by
      rw [← hSt']
      unfold applyIndivConfirmedCollectiveShift
      rw [hok]
      simp only [↓reduceIte, shiftedEscrowNodes, ite_true_eq hb]
    rw [hst']
    refine ⟨rfl, ?_, rfl, rfl, rfl, rfl⟩
    cases hcyc : cyc with
    | nil => rw [hcyc] at hok; simp [isIndivConfirmedEscrowCycleBool] at hok
    | cons b₀ rest =>
      cases hrest : rest with
      | nil => rw [hcyc, hrest] at hok; simp [isIndivConfirmedEscrowCycleBool] at hok
      | cons b₁ tail =>
        let full := b₀ :: b₁ :: tail
        have hbFull : b ∈ full := by simpa [full, hcyc, hrest] using hb
        rcases exists_index_of_mem full hbFull with ⟨i, hi, hix⟩
        have hokFull : isIndivConfirmedEscrowCycleBool st (b₀ :: b₁ :: tail) = true := by
          simpa [hcyc, hrest] using hok
        unfold isIndivConfirmedEscrowCycleBool at hokFull
        simp only [Bool.and_eq_true, List.all_eq_true] at hokFull
        rcases finRange_nodup_and_mem full.length with ⟨_, hmemR⟩
        have hall := hokFull.2 ⟨i, hi⟩ (hmemR ⟨i, hi⟩)
        have hneLoc : (st.nodes (full[i]'hi)).loc ≠
            (st.nodes (full[(i + 1) % full.length]'(Nat.mod_lt _ (by simp [full])))).loc := by
          unfold indivEscrowEdgeOk at hall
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
  have hUnchanged : ∀ b : Fin B, b ∉ cyc → st'.nodes b = st.nodes b := by
    intro b hbNot
    rw [← hSt']
    unfold applyIndivConfirmedCollectiveShift
    rw [hok]
    simp only [↓reduceIte, shiftedEscrowNodes, ite_false_eq hbNot]
  have hFalseAfter : isIndivConfirmedEscrowCycleBool st' cyc = false := by
    cases hcyc : cyc with
    | nil => rfl
    | cons b₀ rest =>
      cases hrest : rest with
      | nil => rfl
      | cons b₁ tail =>
        have hb0 : b₀ ∈ cyc := by rw [hcyc]; exact List.Mem.head _
        have hpIdle := (hMoved b₀ hb0).2.2.2.1
        unfold isIndivConfirmedEscrowCycleBool
        apply Bool.eq_false_iff.mpr
        intro htrue
        simp only [Bool.and_eq_true, List.all_eq_true] at htrue
        rcases finRange_nodup_and_mem (b₀ :: b₁ :: tail).length with ⟨_, hmR⟩
        have h0 := htrue.2 ⟨0, by simp⟩ (hmR ⟨0, by simp⟩)
        unfold indivEscrowEdgeOk at h0
        simp only [Bool.and_eq_true, beq_iff_eq] at h0
        have hp := h0.1.1.1.1.1
        change (st'.nodes b₀).phase = .CommittedEscrow at hp
        rw [hpIdle] at hp
        nomatch hp
  refine ⟨hMoved, hUnchanged, ?_, ?_⟩
  · intro r
    have hrf : isIndivConfirmedEscrowCycleBool st' (rotateList r cyc) = false := by
      rw [isIndivConfirmedEscrowCycleBool_rotateList st' r cyc, hFalseAfter]
    exact ⟨hrf, applyIndivConfirmedCollectiveShift_of_false st' (rotateList r cyc) hrf⟩
  · intro st₂ hMono
    have hEpochLt : ∀ b ∈ cyc, (st.nodes b).epoch < (st₂.nodes b).epoch := by
      intro b hb
      have hBump := (hMoved b hb).2.2.1
      have hLe := hMono b
      omega
    refine ⟨hEpochLt, ?_, ?_⟩
    · intro u w hw heOk hEqLock
      unfold indivEscrowEdgeOk at heOk
      simp only [Bool.and_eq_true, beq_iff_eq] at heOk
      have hls : (st₂.nodes u).lockedSucc = some (w, (st₂.nodes w).epoch) := heOk.1.1.1.2
      rw [hls] at hEqLock
      injection hEqLock with hPair
      have hEpEq : (st₂.nodes w).epoch = (st.nodes w).epoch := congrArg Prod.snd hPair
      have hLt := hEpochLt w hw
      omega
    · intro u w hu heOk hEqPred
      unfold indivEscrowEdgeOk at heOk
      simp only [Bool.and_eq_true, beq_iff_eq] at heOk
      have hlp : (st₂.nodes w).lockedPred = some (u, (st₂.nodes u).epoch) := heOk.1.1.2
      rw [hlp] at hEqPred
      injection hEqPred with hPair
      have hEpEq : (st₂.nodes u).epoch = (st.nodes u).epoch := congrArg Prod.snd hPair
      have hLt := hEpochLt u hu
      omega

-- ============================================================================
-- 2. Four-Attribute Model of Unique Physical Berths `C_total(t) = C_init`
-- ============================================================================

/-- Four-attribute state of a fixed-capacity pool of `C_init` unique physical berths:
    1. physical berth identity `u : Fin C_init`;
    2. immutable primary home `primaryHome : Fin C_init → Fin P` (preserving external primary
       contact reachability when organizational ownership moves to a composite form);
    3. current organizational owner `orgOwner : Fin C_init → Fin V` (a total function, ruling out
       simultaneous ownership of the same physical berth by parent and nested composite forms);
    4. currently seated carrier `resident : Fin C_init → Option (Fin K)`. -/
structure FourAttrBerthPool (C_init P V K : Nat) where
  primaryHome : Fin C_init → Fin P
  orgOwner    : Fin C_init → Fin V
  resident    : Fin C_init → Option (Fin K)

theorem fourAttrBerthPool_ext {C_init P V K : Nat}
    {a b : FourAttrBerthPool C_init P V K}
    (h1 : a.primaryHome = b.primaryHome)
    (h2 : a.orgOwner = b.orgOwner)
    (h3 : a.resident = b.resident) : a = b := by
  cases a; cases b; dsimp at h1 h2 h3; subst h1 h2 h3; rfl

/-- Physical berth capacity currently held by organizational vessel `v : Fin V`. -/
def physCap {C_init V : Nat} (orgOwner : Fin C_init → Fin V) (v : Fin V) : Nat :=
  countAt orgOwner v

/-- Physical berth count belonging to immutable primary form `p : Fin P`. -/
def primaryCap {C_init P : Nat} (primaryHome : Fin C_init → Fin P) (p : Fin P) : Nat :=
  countAt primaryHome p

/-- Transfer organizational rights over `selected` physical berths to composite (or nested outer
    composite) vessel `vComp`, keeping `primaryHome` and `resident` unchanged. -/
def birthOrNestTransfer {C_init P V K : Nat}
    (pool : FourAttrBerthPool C_init P V K)
    (selected : Fin C_init → Bool) (vComp : Fin V) : FourAttrBerthPool C_init P V K :=
  { primaryHome := pool.primaryHome
    orgOwner    := fun u => if selected u then vComp else pool.orgOwner u
    resident    := pool.resident }

/-- Apply an arbitrary sequence of composite births and multi-level nested transfers. -/
def applyNestedTransfers {C_init P V K : Nat}
    (pool : FourAttrBerthPool C_init P V K) :
    List ((Fin C_init → Bool) × Fin V) → FourAttrBerthPool C_init P V K
  | [] => pool
  | (sel, vComp) :: rest => applyNestedTransfers (birthOrNestTransfer pool sel vComp) rest

/-- Dissolve composite vessel `vComp`, returning each of its physical berths to `priorOwner u`. -/
def dissolveCompositeOwner {C_init P V K : Nat}
    (pool : FourAttrBerthPool C_init P V K)
    (priorOwner : Fin C_init → Fin V) (vComp : Fin V) : FourAttrBerthPool C_init P V K :=
  { primaryHome := pool.primaryHome
    orgOwner    := fun u => if pool.orgOwner u = vComp then priorOwner u else pool.orgOwner u
    resident    := pool.resident }

/-- Cascade dissolution of any set of reclaimed composite forms `reclaimed : Fin V → Bool` back to
    `fallbackOwner` (such as immediate surviving sub-owners or embedded primary owners). -/
def cascadeDissolvePool {C_init P V K : Nat}
    (pool : FourAttrBerthPool C_init P V K)
    (fallbackOwner : Fin C_init → Fin V)
    (reclaimed : Fin V → Bool) : FourAttrBerthPool C_init P V K :=
  { primaryHome := pool.primaryHome
    orgOwner    := fun u => if reclaimed (pool.orgOwner u) then fallbackOwner u else pool.orgOwner u
    resident    := pool.resident }

theorem applyNestedTransfers_invariants {C_init P V K : Nat}
    (pool : FourAttrBerthPool C_init P V K) :
    ∀ (ops : List ((Fin C_init → Bool) × Fin V)),
      (applyNestedTransfers pool ops).primaryHome = pool.primaryHome ∧
      (applyNestedTransfers pool ops).resident = pool.resident ∧
      sumNatFin (physCap (applyNestedTransfers pool ops).orgOwner) = C_init
  | [] => ⟨rfl, rfl, sumNatFin_countAt pool.orgOwner⟩
  | (sel, vComp) :: rest => by
    dsimp [applyNestedTransfers]
    have ih := applyNestedTransfers_invariants (birthOrNestTransfer pool sel vComp) rest
    exact ⟨ih.1, ih.2.1, ih.2.2⟩

/-- **Theorem 2.1 (`C_total(t) = C_init` Exact Capacity Conservation, No Double Ownership, Primary
    Visibility, and Dissolution Reversibility):**
    For any `pool : FourAttrBerthPool C_init P V K`:
    1. **Exclusive organizational ownership:** no physical berth `u : Fin C_init` can be owned by
       two distinct forms `v₁ ≠ v₂` (`¬ (pool.orgOwner u = v₁ ∧ pool.orgOwner u = v₂)`), and its
       indicator across all `Fin V` sums to `1`;
    2. **Exact total budget `C_init` and immutable `primaryHome`:** across single composite birth,
       arbitrary multi-level nested transfers `ops`, single dissolution, and cascade dissolution,
       `∑_{v : Fin V} physCap orgOwner_t v = C_init` holds identically while `primaryHome` and
       `primaryCap primaryHome p` remain completely invariant;
    3. **Exact single-composite dissolution reversibility:** if `vComp` initially owns `0` berths
       (`∀ u, pool.orgOwner u ≠ vComp`), then `birthOrNestTransfer pool selected vComp` assigns
       `physCap = countFin selected` berths to `vComp`, and `dissolveCompositeOwner` recovers `pool`
       identically;
    4. **Exact cascade dissolution reversibility:** after any sequence of nested births reaching
       `pool_t` (with the same `primaryHome` and `resident`), if every berth whose owner changed
       from `pool.orgOwner` now sits in a reclaimed composite (`reclaimed (pool_t.orgOwner u) = true`)
       and none of the original owners `pool.orgOwner u` are reclaimed, `cascadeDissolvePool`
       recovers `pool` identically. -/
theorem four_attr_budget_conservation_and_dissolution_reversibility {C_init P V K : Nat}
    (pool : FourAttrBerthPool C_init P V K)
    (selected : Fin C_init → Bool) (vComp : Fin V)
    (ops : List ((Fin C_init → Bool) × Fin V))
    (reclaimed : Fin V → Bool) :
    (∀ (u : Fin C_init) (v₁ v₂ : Fin V),
      v₁ ≠ v₂ → ¬ (pool.orgOwner u = v₁ ∧ pool.orgOwner u = v₂)) ∧
    (∀ u : Fin C_init, sumNatFin (fun v : Fin V => if pool.orgOwner u == v then 1 else 0) = 1) ∧
    (sumNatFin (physCap pool.orgOwner) = C_init ∧
     sumNatFin (physCap (birthOrNestTransfer pool selected vComp).orgOwner) = C_init ∧
     sumNatFin (physCap (applyNestedTransfers pool ops).orgOwner) = C_init ∧
     sumNatFin (physCap (dissolveCompositeOwner pool pool.orgOwner vComp).orgOwner) = C_init ∧
     sumNatFin (physCap (cascadeDissolvePool pool pool.orgOwner reclaimed).orgOwner) = C_init) ∧
    ((applyNestedTransfers pool ops).primaryHome = pool.primaryHome ∧
     ∀ p : Fin P, primaryCap (applyNestedTransfers pool ops).primaryHome p =
       primaryCap pool.primaryHome p) ∧
    ((∀ u : Fin C_init, pool.orgOwner u ≠ vComp) →
      physCap (birthOrNestTransfer pool selected vComp).orgOwner vComp = countFin selected ∧
      dissolveCompositeOwner (birthOrNestTransfer pool selected vComp) pool.orgOwner vComp = pool) ∧
    (∀ (pool_t : FourAttrBerthPool C_init P V K),
      pool_t.primaryHome = pool.primaryHome →
      pool_t.resident = pool.resident →
      (∀ u : Fin C_init, pool_t.orgOwner u ≠ pool.orgOwner u →
        reclaimed (pool_t.orgOwner u) = true) →
      (∀ u : Fin C_init, reclaimed (pool.orgOwner u) = false) →
      cascadeDissolvePool pool_t pool.orgOwner reclaimed = pool) := by
  have hOps := applyNestedTransfers_invariants pool ops
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v₁ v₂ hne ⟨h1, h2⟩
    exact hne (h1.symm.trans h2)
  · intro u
    exact sumNatFin_delta (pool.orgOwner u)
  · exact ⟨sumNatFin_countAt pool.orgOwner,
           sumNatFin_countAt _,
           hOps.2.2,
           sumNatFin_countAt _,
           sumNatFin_countAt _⟩
  · refine ⟨hOps.1, fun p => ?_⟩
    rw [hOps.1]
  · intro hFresh
    refine ⟨?_, ?_⟩
    · unfold physCap countAt birthOrNestTransfer
      apply countFin_ext
      intro u
      dsimp only
      cases hs : selected u
      · simp [beq_false_of_ne (hFresh u)]
      · simp
    · refine fourAttrBerthPool_ext rfl ?_ rfl
      funext u
      dsimp only [dissolveCompositeOwner, birthOrNestTransfer]
      by_cases hs : selected u
      · simp [hs]
      · simp [hs, hFresh u]
  · intro pool_t hPrim hRes hChanged hOrigAlive
    refine fourAttrBerthPool_ext hPrim ?_ hRes
    funext u
    dsimp [cascadeDissolvePool]
    by_cases heq : pool_t.orgOwner u = pool.orgOwner u
    · rw [heq, hOrigAlive u]
      rfl
    · rw [hChanged u heq]
      simp

/-- Stack-backed four-attribute physical berth pool recording each berth's local parent-owner
    return stack so composite dissolution restores prior owners intrinsically from state alone
    (requiring no external `priorOwner` oracle). -/
structure StackBerthPool (C_init P V K : Nat) where
  pool       : FourAttrBerthPool C_init P V K
  ownerStack : Fin C_init → List (Fin V)

theorem stackBerthPool_ext {C_init P V K : Nat}
    {a b : StackBerthPool C_init P V K}
    (h1 : a.pool = b.pool) (h2 : a.ownerStack = b.ownerStack) : a = b := by
  cases a; cases b; dsimp at h1 h2; subst h1 h2; rfl

/-- Push current organizational owners onto the local return stack of `selected` physical berths
    when delegating them to `vComp`. -/
def pushBirthOrNest {C_init P V K : Nat}
    (st : StackBerthPool C_init P V K)
    (selected : Fin C_init → Bool) (vComp : Fin V) : StackBerthPool C_init P V K :=
  { pool := birthOrNestTransfer st.pool selected vComp
    ownerStack := fun u =>
      if selected u then st.pool.orgOwner u :: st.ownerStack u else st.ownerStack u }

/-- Intrinsic composite dissolution: pops each `vComp`-owned berth's local return stack to restore
    its previous owner without any external `priorOwner` map. -/
def popDissolveComposite {C_init P V K : Nat}
    (st : StackBerthPool C_init P V K) (vComp : Fin V) : StackBerthPool C_init P V K :=
  { pool :=
      { primaryHome := st.pool.primaryHome
        orgOwner := fun u =>
          if st.pool.orgOwner u = vComp then
            (st.ownerStack u).headD (st.pool.orgOwner u)
          else
            st.pool.orgOwner u
        resident := st.pool.resident }
    ownerStack := fun u =>
      if st.pool.orgOwner u = vComp then (st.ownerStack u).tail else st.ownerStack u }

/-- **Theorem 2.1b (Intrinsic Stack-Backed Dissolution Reversibility without External Oracle):**
    Both `pushBirthOrNest` and `popDissolveComposite` conserve `∑_v physCap = C_init`, and whenever
    `vComp` initially owns `0` berths (`∀ u, st.pool.orgOwner u ≠ vComp`), `popDissolveComposite`
    recovers the exact pre-birth `StackBerthPool` `st` from `pushBirthOrNest st selected vComp`
    alone. -/
theorem stack_birth_pop_intrinsic_reversibility {C_init P V K : Nat}
    (st : StackBerthPool C_init P V K)
    (selected : Fin C_init → Bool) (vComp : Fin V) :
    sumNatFin (physCap (pushBirthOrNest st selected vComp).pool.orgOwner) = C_init ∧
    sumNatFin (physCap (popDissolveComposite st vComp).pool.orgOwner) = C_init ∧
    ((∀ u : Fin C_init, st.pool.orgOwner u ≠ vComp) →
      popDissolveComposite (pushBirthOrNest st selected vComp) vComp = st) := by
  refine ⟨sumNatFin_countAt _, sumNatFin_countAt _, ?_⟩
  intro hFresh
  refine stackBerthPool_ext ?_ ?_
  · refine fourAttrBerthPool_ext rfl ?_ rfl
    funext u
    dsimp only [popDissolveComposite, pushBirthOrNest, birthOrNestTransfer]
    by_cases hs : selected u
    · simp [hs]
    · simp [hs, hFresh u]
  · funext u
    dsimp only [popDissolveComposite, pushBirthOrNest, birthOrNestTransfer]
    by_cases hs : selected u
    · simp [hs]
    · simp [hs, hFresh u]

/-- Admissible ownership reassignment for birthing fresh composite `vComp` by carrier subset
    `birthingCarrier : Fin K → Bool` **without evicting or forcibly co-opting non-participating
    seated carriers**:
    - `vComp` initially owns `0` berths (`∀ u, pool.orgOwner u ≠ vComp`);
    - any physical berth `u` occupied by a carrier `k` with `birthingCarrier k = false` keeps its
      existing organizational owner (`orgOwner' u = pool.orgOwner u`). -/
def AdmissibleNonEvictingBirth {C_init P V K : Nat}
    (pool : FourAttrBerthPool C_init P V K)
    (birthingCarrier : Fin K → Bool)
    (vComp : Fin V)
    (orgOwner' : Fin C_init → Fin V) : Prop :=
  (∀ u : Fin C_init, pool.orgOwner u ≠ vComp) ∧
  (∀ (u : Fin C_init) (k : Fin K),
    pool.resident u = some k → birthingCarrier k = false → orgOwner' u = pool.orgOwner u)

/-- Number of physical berths of share `s` occupied by non-participating carriers. -/
def nonBirthingBerthsOnShare {C_init P V K : Nat}
    (pool : FourAttrBerthPool C_init P V K)
    (birthingCarrier : Fin K → Bool)
    (s : Fin V) : Nat :=
  countFin (fun u =>
    (pool.orgOwner u == s) &&
    match pool.resident u with
    | some k => !birthingCarrier k
    | none   => false)

/-- Number of physical berths transferred from share `s` to `vComp`. -/
def delegatedBerthsFromShare {C_init V : Nat}
    (orgOwner orgOwner' : Fin C_init → Fin V) (s vComp : Fin V) : Nat :=
  countFin (fun u => (orgOwner u == s) && (orgOwner' u == vComp))

theorem countFin_le_of_imp :
    ∀ {n : Nat} (p q : Fin n → Bool),
      (∀ i, p i = true → q i = true) → countFin p ≤ countFin q
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, p, q, himp => by
    unfold countFin
    have ih := countFin_le_of_imp (fun i : Fin n => p i.succ) (fun i : Fin n => q i.succ)
      (fun i hp => himp i.succ hp)
    cases hp0 : p 0
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      cases hq0 : q 0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    · have hq0 : q 0 = true := himp 0 hp0
      rw [hq0]
      simp only [↓reduceIte]
      omega

/-- **Theorem 2.2a (Share-Level Birth Bound and Impossibility under Non-Participating Saturation):**
    Under `AdmissibleNonEvictingBirth pool birthingCarrier vComp orgOwner'`, on every existing
    share `s : Fin V`:
    1. `nonBirthingBerthsOnShare pool birthingCarrier s + delegatedBerthsFromShare pool.orgOwner orgOwner' s vComp ≤ physCap pool.orgOwner s`;
    2. Consequently, if every physical berth of share `s` is occupied by a non-participating
       carrier (`∀ u, pool.orgOwner u = s → ∃ k, pool.resident u = some k ∧ birthingCarrier k = false`),
       then **zero** berths can be transferred from `s` to `vComp`
       (`delegatedBerthsFromShare pool.orgOwner orgOwner' s vComp = 0`), so no admissible
       non-evicting birth can acquire `≥ 1` berth from `s`. -/
theorem non_evicting_birth_share_bound_and_block {C_init P V K : Nat}
    (pool : FourAttrBerthPool C_init P V K)
    (birthingCarrier : Fin K → Bool)
    (vComp s : Fin V)
    (orgOwner' : Fin C_init → Fin V)
    (hAdm : AdmissibleNonEvictingBirth pool birthingCarrier vComp orgOwner') :
    (nonBirthingBerthsOnShare pool birthingCarrier s +
      delegatedBerthsFromShare pool.orgOwner orgOwner' s vComp ≤
      physCap pool.orgOwner s) ∧
    ((∀ u : Fin C_init, pool.orgOwner u = s →
        ∃ k : Fin K, pool.resident u = some k ∧ birthingCarrier k = false) →
      delegatedBerthsFromShare pool.orgOwner orgOwner' s vComp = 0) := by
  let pStay : Fin C_init → Bool := fun u =>
    (pool.orgOwner u == s) &&
    match pool.resident u with
    | some k => !birthingCarrier k
    | none   => false
  let pDel : Fin C_init → Bool := fun u =>
    (pool.orgOwner u == s) && (orgOwner' u == vComp)
  have hDisj : ∀ u : Fin C_init, pStay u = true → pDel u = false := by
    intro u hs
    dsimp [pStay] at hs
    simp only [Bool.and_eq_true, beq_iff_eq] at hs
    cases hres : pool.resident u with
    | none => rw [hres] at hs; nomatch hs.2
    | some k =>
      rw [hres] at hs
      dsimp only at hs
      have hbf : birthingCarrier k = false := by
        cases hbk : birthingCarrier k
        · rfl
        · rw [hbk] at hs; nomatch hs.2
      have hKeep := hAdm.2 u k hres hbf
      have hNeComp : orgOwner' u ≠ vComp := by
        rw [hKeep]; exact hAdm.1 u
      dsimp [pDel]
      rw [beq_false_of_ne hNeComp, Bool.and_false]
  have hSumEq : nonBirthingBerthsOnShare pool birthingCarrier s +
      delegatedBerthsFromShare pool.orgOwner orgOwner' s vComp =
      countFin (fun u => pStay u || pDel u) :=
    (countFin_disjoint_or pStay pDel hDisj).symm
  have hLeCap : countFin (fun u => pStay u || pDel u) ≤ physCap pool.orgOwner s := by
    unfold physCap countAt
    apply countFin_le_of_imp
    intro u hor
    simp only [Bool.or_eq_true] at hor
    rcases hor with h1 | h2
    · dsimp [pStay] at h1; simp only [Bool.and_eq_true] at h1; exact h1.1
    · dsimp [pDel] at h2; simp only [Bool.and_eq_true] at h2; exact h2.1
  refine ⟨by rw [hSumEq]; exact hLeCap, ?_⟩
  intro hAllOther
  apply (countFin_eq_zero_iff pDel).mpr
  intro u
  by_cases hu : pool.orgOwner u = s
  · rcases hAllOther u hu with ⟨k, hres, hbf⟩
    have hKeep := hAdm.2 u k hres hbf
    have hNeComp : orgOwner' u ≠ vComp := by rw [hKeep]; exact hAdm.1 u
    dsimp [pDel]
    rw [beq_false_of_ne hNeComp, Bool.and_false]
  · dsimp [pDel]
    rw [beq_false_of_ne hu, Bool.false_and]

/-- **Theorem 2.2b (Unilateral Birth Impossibility under Full Saturation — Joint Participation Required):**
    Suppose all `C_init` physical berths are occupied (`∀ u, ∃ k, pool.resident u = some k`), each
    carrier occupies at most one physical berth (`∀ u₁ u₂ k, pool.resident u₁ = some k → pool.resident u₂ = some k → u₁ = u₂`),
    and a composite form `vComp` requires at least `1` physical berth from each of two distinct
    shares `s₁ ≠ s₂`. Then:
    1. **Unilateral impossibility:** for **every** single carrier `k₀ : Fin K`, there is **no**
       `orgOwner'` satisfying `AdmissibleNonEvictingBirth pool (fun k => k == k₀) vComp orgOwner'`
       with `1 ≤ delegatedBerthsFromShare ... s₁ vComp` and `1 ≤ delegatedBerthsFromShare ... s₂ vComp`;
    2. **Joint participation lower bound (`2 ≤ countFin birthingCarrier`):** any `birthingCarrier`
       supporting such a non-evicting multi-share birth under full saturation necessarily involves
       **at least two distinct carriers** (`2 ≤ countFin birthingCarrier`). -/
theorem saturated_birth_requires_joint_carrier_participation {C_init P V K : Nat}
    (pool : FourAttrBerthPool C_init P V K)
    (hFull : ∀ u : Fin C_init, ∃ k : Fin K, pool.resident u = some k)
    (hUniqueSeat : ∀ (u₁ u₂ : Fin C_init) (k : Fin K),
      pool.resident u₁ = some k → pool.resident u₂ = some k → u₁ = u₂)
    (vComp s₁ s₂ : Fin V) (hsNe : s₁ ≠ s₂) :
    (∀ (k₀ : Fin K) (orgOwner' : Fin C_init → Fin V),
      AdmissibleNonEvictingBirth pool (fun k => k == k₀) vComp orgOwner' →
      1 ≤ delegatedBerthsFromShare pool.orgOwner orgOwner' s₁ vComp →
      1 ≤ delegatedBerthsFromShare pool.orgOwner orgOwner' s₂ vComp →
      False) ∧
    (∀ (birthingCarrier : Fin K → Bool) (orgOwner' : Fin C_init → Fin V),
      AdmissibleNonEvictingBirth pool birthingCarrier vComp orgOwner' →
      1 ≤ delegatedBerthsFromShare pool.orgOwner orgOwner' s₁ vComp →
      1 ≤ delegatedBerthsFromShare pool.orgOwner orgOwner' s₂ vComp →
      2 ≤ countFin birthingCarrier) := by
  have extractBirthingWitness :
      ∀ (bc : Fin K → Bool) (orgOwner' : Fin C_init → Fin V) (s : Fin V),
        AdmissibleNonEvictingBirth pool bc vComp orgOwner' →
        1 ≤ delegatedBerthsFromShare pool.orgOwner orgOwner' s vComp →
        ∃ (u : Fin C_init) (k : Fin K),
          pool.orgOwner u = s ∧ pool.resident u = some k ∧ bc k = true := by
    intro bc orgOwner' s hAdm hPos
    rcases findFin (fun u => (pool.orgOwner u == s) && (orgOwner' u == vComp))
      (by unfold delegatedBerthsFromShare at hPos; omega) with ⟨u, hu⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hu
    rcases hFull u with ⟨k, hkRes⟩
    cases hbk : bc k
    · exfalso
      have hKeep := hAdm.2 u k hkRes hbk
      rw [hKeep] at hu
      exact hAdm.1 u hu.2
    · exact ⟨u, k, hu.1, hkRes, hbk⟩
  refine ⟨?_, ?_⟩
  · intro k₀ orgOwner' hAdm hDel1 hDel2
    rcases extractBirthingWitness (fun k => k == k₀) orgOwner' s₁ hAdm hDel1 with
      ⟨u₁, k₁, hs1, hr1, hk1⟩
    rcases extractBirthingWitness (fun k => k == k₀) orgOwner' s₂ hAdm hDel2 with
      ⟨u₂, k₂, hs2, hr2, hk2⟩
    have heq1 : k₁ = k₀ := beq_iff_eq.mp hk1
    have heq2 : k₂ = k₀ := beq_iff_eq.mp hk2
    rw [heq1] at hr1
    rw [heq2] at hr2
    have huEq : u₁ = u₂ := hUniqueSeat u₁ u₂ k₀ hr1 hr2
    subst huEq
    exact hsNe (hs1.symm.trans hs2)
  · intro bc orgOwner' hAdm hDel1 hDel2
    rcases extractBirthingWitness bc orgOwner' s₁ hAdm hDel1 with ⟨u₁, k₁, hs1, hr1, hk1⟩
    rcases extractBirthingWitness bc orgOwner' s₂ hAdm hDel2 with ⟨u₂, k₂, hs2, hr2, hk2⟩
    have hkNe : k₁ ≠ k₂ := by
      intro hkEq
      subst hkEq
      have huEq : u₁ = u₂ := hUniqueSeat u₁ u₂ k₁ hr1 hr2
      subst huEq
      exact hsNe (hs1.symm.trans hs2)
    exact countFin_ge_two_of_two bc k₁ k₂ hkNe hk1 hk2

/-- **Theorem 2.3 (Zero Single-Carrier Movement under `C_total(t) = C_init` Full Occupancy,
    Regardless of Composite Forms):**
    Suppose every physical berth `u : Fin C_init` holds `1` carrier (`∀ u, countAt placement u = 1`),
    and let `orgOwner : Fin C_init → Fin V` be **any** organizational ownership map (with arbitrary
    primary and nested composite forms, `∑_v physCap orgOwner v = C_init`). Then:
    1. **Physical berth zero-move law:** for any `placement' : Fin K → Fin C_init` respecting
       `∀ u, countAt placement' u ≤ 1` and `movedCount placement placement' ≤ 1`, necessarily
       `placement' = placement` (`movedCount placement placement' = 0`);
    2. **Induced saturation on every primary and composite vessel:** projecting carrier locations to
       organizational vessels `vesselLoc := fun i => orgOwner (placement i)` saturates every vessel
       `v : Fin V` (`countAt vesselLoc v = physCap orgOwner v`);
    3. **Organizational vessel zero-move law:** for any `vesselLoc' : Fin K → Fin V` respecting
       `∀ v, countAt vesselLoc' v ≤ physCap orgOwner v` and `movedCount vesselLoc vesselLoc' ≤ 1`,
       necessarily `vesselLoc' = vesselLoc` (`0` single-carrier vessel moves even with composites). -/
theorem fixed_capacity_saturated_zero_single_move_with_composites {C_init V K : Nat}
    (orgOwner : Fin C_init → Fin V)
    (placement : Fin K → Fin C_init)
    (hFullPhys : ∀ u : Fin C_init, countAt placement u = 1) :
    let vesselLoc : Fin K → Fin V := fun i => orgOwner (placement i)
    (∀ (placement' : Fin K → Fin C_init),
      (∀ u : Fin C_init, countAt placement' u ≤ 1) →
      movedCount placement placement' ≤ 1 →
      placement' = placement ∧ movedCount placement placement' = 0) ∧
    (∀ v : Fin V, countAt vesselLoc v = physCap orgOwner v) ∧
    (∀ (vesselLoc' : Fin K → Fin V),
      (∀ v : Fin V, countAt vesselLoc' v ≤ physCap orgOwner v) →
      movedCount vesselLoc vesselLoc' ≤ 1 →
      vesselLoc' = vesselLoc ∧ movedCount vesselLoc vesselLoc' = 0) := by
  dsimp only
  have hPhysZero : ∀ (placement' : Fin K → Fin C_init),
      (∀ u : Fin C_init, countAt placement' u ≤ 1) →
      movedCount placement placement' ≤ 1 →
      placement' = placement ∧ movedCount placement placement' = 0 := by
    intro placement' hLe1 hMoveLe1
    have h := saturated_single_carrier_zero_moves (fun _ : Fin C_init => 1)
      placement placement' () hFullPhys hLe1 hMoveLe1
    exact ⟨h.1, h.2.1⟩
  have hVesselSat : ∀ v : Fin V,
      countAt (fun i => orgOwner (placement i)) v = physCap orgOwner v := by
    have hSumOnes : ∀ m : Nat, sumNatFin (fun _ : Fin m => 1) = m := by
      intro m; induction m with
      | zero => rfl
      | succ n ih => unfold sumNatFin; dsimp only; rw [ih]; omega
    have hKEq : K = C_init := by
      have h1 := sumNatFin_countAt placement
      have h2 : (fun u : Fin C_init => countAt placement u) = (fun _ => 1) :=
        funext hFullPhys
      rw [h2, hSumOnes C_init] at h1
      exact h1.symm
    subst hKEq
    have hInj : ∀ i₁ i₂ : Fin K, placement i₁ = placement i₂ → i₁ = i₂ := by
      intro i₁ i₂ heq
      by_cases hij : i₁ = i₂
      · exact hij
      · exfalso
        let u := placement i₁
        have hge2 := countFin_ge_two_of_two (fun r => placement r == u) i₁ i₂ hij
          (beq_iff_eq.mpr rfl) (beq_iff_eq.mpr heq.symm)
        have h1 := hFullPhys u
        unfold countAt at h1
        omega
    let invPlacement : Fin K → Fin K := fun u =>
      (findFin (fun i => placement i == u) (by
        have h1 := hFullPhys u; unfold countAt at h1; omega)).1
    have hRight : ∀ u : Fin K, placement (invPlacement u) = u := by
      intro u
      exact beq_iff_eq.mp (findFin (fun i => placement i == u) _).2
    have hLeft : ∀ i : Fin K, invPlacement (placement i) = i := by
      intro i
      exact hInj _ i (hRight (placement i))
    intro v
    unfold countAt physCap
    change countFin (fun i : Fin K => orgOwner (placement i) == v) =
      countFin (fun u : Fin K => orgOwner u == v)
    exact countFin_bijection_invariant (fun u : Fin K => orgOwner u == v)
      placement invPlacement hLeft hRight
  refine ⟨hPhysZero, hVesselSat, ?_⟩
  intro vesselLoc' hLeCap hMoveLe1
  have h := saturated_single_carrier_zero_moves (physCap orgOwner)
    (fun i => orgOwner (placement i)) vesselLoc' () hVesselSat hLeCap hMoveLe1
  exact ⟨h.1, h.2.1⟩

-- ============================================================================
-- 3. Saved Agreement Correctness, Safety, Causal Locality, and Efficiency
-- ============================================================================

/-- Per-berth state in a four-attribute world with saved periodic agreements.
    Contains **zero numeric cost constants**: only physical/organizational ownership, resident
    carrier, saved continuation relation fields, and a non-essential external contact field
    reachable through `primaryHome u`. -/
structure SavedBerthState (C_init V K : Nat) where
  orgOwner         : Fin V
  resident         : Option (Fin K)
  expectedResident : Option (Fin K)
  expectedOwner    : Option (Fin V)
  nextTargetBerth  : Option (Fin C_init)
  readyForTurn     : Bool
  syncPhase        : Nat
  externalNote     : Nat
  deriving DecidableEq, Repr

/-- World over `C_init` unique physical berths with immutable `primaryHome : Fin C_init → Fin P`. -/
structure SavedAgreementWorld (C_init P V K : Nat) where
  primaryHome : Fin C_init → Fin P
  berths      : Fin C_init → SavedBerthState C_init V K

theorem savedAgreementWorld_ext {C_init P V K : Nat}
    {w₁ w₂ : SavedAgreementWorld C_init P V K}
    (hp : w₁.primaryHome = w₂.primaryHome)
    (hb : w₁.berths = w₂.berths) : w₁ = w₂ := by
  cases w₁; cases w₂; dsimp at hp hb; subst hp hb; rfl

def savedWorldOrgOwner {C_init P V K : Nat}
    (world : SavedAgreementWorld C_init P V K) : Fin C_init → Fin V :=
  fun u => (world.berths u).orgOwner

/-- Projection of `SavedAgreementWorld` onto the underlying four-attribute physical berth pool
    `FourAttrBerthPool C_init P V K`. -/
def toFourAttrPool {C_init P V K : Nat}
    (world : SavedAgreementWorld C_init P V K) : FourAttrBerthPool C_init P V K :=
  { primaryHome := world.primaryHome
    orgOwner    := savedWorldOrgOwner world
    resident    := fun u => (world.berths u).resident }

/-- Count of physical berths currently holding carrier `c : Fin K`. -/
def carrierSeatCount {C_init P V K : Nat}
    (world : SavedAgreementWorld C_init P V K) (c : Fin K) : Nat :=
  countFin (fun u : Fin C_init => (world.berths u).resident == some c)

/-- Total occupied physical berths across `Fin C_init`. -/
def occupiedBerthCount {C_init P V K : Nat}
    (world : SavedAgreementWorld C_init P V K) : Nat :=
  countFin (fun u : Fin C_init => (world.berths u).resident.isSome)

/-- Occupied physical berths currently belonging to organizational vessel `v : Fin V`. -/
def vesselOccupiedCount {C_init P V K : Nat}
    (world : SavedAgreementWorld C_init P V K) (v : Fin V) : Nat :=
  countFin (fun u : Fin C_init =>
    ((world.berths u).orgOwner == v) && (world.berths u).resident.isSome)

/-- Edge-level check for `EssentialRelationsIntact` along `cur → nxt` (pure structural check,
    zero prescribed numeric cost). -/
def essentialEdgeIntactBool {C_init P V K : Nat}
    (world : SavedAgreementWorld C_init P V K)
    (phase₀ : Nat) (cur nxt : Fin C_init) : Bool :=
  let bc := world.berths cur
  let bn := world.berths nxt
  bc.resident.isSome &&
  (bc.expectedResident == bc.resident) &&
  (bc.expectedOwner == some bc.orgOwner) &&
  bc.readyForTurn &&
  (bc.syncPhase == phase₀) &&
  (bn.syncPhase == phase₀) &&
  (bc.nextTargetBerth == some nxt) &&
  (cur != nxt)

/-- Boolean decision for `EssentialRelationsIntact` on a saved periodic contour `contour`
    (`2 ≤ contour.length`, `contour.Nodup`, seated carriers, intact closed continuation targets,
    unhijacked organizational owners, and coherent readiness/phase on all physical berths of the
    contour). -/
def essentialRelationsIntactBool {C_init P V K : Nat}
    (world : SavedAgreementWorld C_init P V K)
    (contour : List (Fin C_init)) : Bool :=
  match contour with
  | [] => false
  | [_] => false
  | u₀ :: u₁ :: rest =>
    let full := u₀ :: u₁ :: rest
    let phase₀ := (world.berths u₀).syncPhase
    decide full.Nodup &&
    (List.finRange full.length).all (fun idx =>
      essentialEdgeIntactBool world phase₀ (full[idx.val]'idx.isLt)
        (full[(idx.val + 1) % full.length]'(Nat.mod_lt _ (by simp [full]))))

/-- Proposition form of `essentialRelationsIntactBool` (contains no hardcoded cost constants). -/
def EssentialRelationsIntact {C_init P V K : Nat}
    (world : SavedAgreementWorld C_init P V K)
    (contour : List (Fin C_init)) : Prop :=
  essentialRelationsIntactBool world contour = true

/-- Cyclic continuation step along a saved agreement contour `contour`:
    when `essentialRelationsIntactBool world contour = true`, each carrier on `u ∈ contour`
    advances forward into `cycleShift contour u` (so berth `u` receives the resident from its
    contour predecessor `cycleShift contour.reverse u`) and `syncPhase` advances synchronously by
    `+1` on `contour`; if `EssentialRelationsIntact` is violated, the transition is blocked
    (`world` is unchanged). -/
def stepSavedContour {C_init P V K : Nat}
    (world : SavedAgreementWorld C_init P V K)
    (contour : List (Fin C_init)) : SavedAgreementWorld C_init P V K :=
  if essentialRelationsIntactBool world contour then
    { primaryHome := world.primaryHome
      berths := fun u =>
        if u ∈ contour then
          let b := world.berths u
          let pred := cycleShift contour.reverse u
          { b with
            resident         := (world.berths pred).resident
            expectedResident := (world.berths pred).expectedResident
            syncPhase        := b.syncPhase + 1 }
        else
          world.berths u }
  else
    world

theorem mem_cycleShift_reverse_of_mem {α : Type} [DecidableEq α]
    (cyc : List α) (hnd : cyc.Nodup) {u : α} (hu : u ∈ cyc) :
    cycleShift cyc.reverse u ∈ cyc := by
  have hndRev : cyc.reverse.Nodup := nodup_reverse_of_nodup cyc hnd
  have huRev : u ∈ cyc.reverse := List.mem_reverse.mpr hu
  rcases exists_index_of_mem cyc.reverse huRev with ⟨i, hi, hix⟩
  rw [← hix, cycleShift_getElem cyc.reverse hndRev i hi]
  exact List.mem_reverse.mp (List.getElem_mem (Nat.mod_lt _ (Nat.zero_lt_of_lt hi)))

theorem cycleShift_iter_getElem {α : Type} [DecidableEq α]
    (cyc : List α) (hnd : cyc.Nodup) :
    ∀ (i : Nat) (hi : i < cyc.length) (t : Nat),
      advance (cycleShift cyc) t (cyc[i]'hi) =
        cyc[(i + t) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))
  | i, hi, 0 => by
    dsimp [advance]
    exact (getElem_congr_idx cyc (Nat.mod_eq_of_lt hi) _ hi).symm
  | i, hi, t + 1 => by
    rw [advance_succ, cycleShift_iter_getElem cyc hnd i hi t,
        cycleShift_getElem cyc hnd _ (Nat.mod_lt _ (Nat.zero_lt_of_lt hi))]
    by_cases hlen1 : cyc.length = 1
    · apply getElem_congr_idx cyc
      have h1 : ((i + t) % cyc.length + 1) % cyc.length = 0 := by
        rw [hlen1]; exact Nat.mod_one _
      have h2 : (i + (t + 1)) % cyc.length = 0 := by
        rw [hlen1]; exact Nat.mod_one _
      omega
    · have h1lt : 1 < cyc.length := by have := Nat.zero_lt_of_lt hi; omega
      apply getElem_congr_idx cyc
      rw [mod_add_one_mod (i + t) cyc.length h1lt]
      exact congrArg (· % cyc.length) (by omega)

theorem cycleShift_period_return {α : Type} [DecidableEq α]
    (cyc : List α) (hnd : cyc.Nodup) (x : α) :
    advance (cycleShift cyc) cyc.length x = x := by
  by_cases hx : x ∈ cyc
  · rcases exists_index_of_mem cyc hx with ⟨i, hi, hix⟩
    rw [← hix, cycleShift_iter_getElem cyc hnd i hi cyc.length]
    have hm : (i + cyc.length) % cyc.length = i := by
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    exact getElem_congr_idx cyc hm _ hi
  · suffices ∀ t : Nat, advance (cycleShift cyc) t x = x from this cyc.length
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [advance_succ, ih, cycleShift_not_mem cyc x hx]

theorem stepSavedContour_preserves_intact {C_init P V K : Nat}
    (world : SavedAgreementWorld C_init P V K)
    (contour : List (Fin C_init))
    (hIntact : EssentialRelationsIntact world contour) :
    EssentialRelationsIntact (stepSavedContour world contour) contour := by
  unfold EssentialRelationsIntact at hIntact ⊢
  cases hcon : contour with
  | nil => rw [hcon] at hIntact; simp [essentialRelationsIntactBool] at hIntact
  | cons u₀ rest =>
    cases hrest : rest with
    | nil => rw [hcon, hrest] at hIntact; simp [essentialRelationsIntactBool] at hIntact
    | cons u₁ tail =>
      let full := u₀ :: u₁ :: tail
      have hIntFull : essentialRelationsIntactBool world (u₀ :: u₁ :: tail) = true := by
        simpa [hcon, hrest] using hIntact
      let world' := stepSavedContour world (u₀ :: u₁ :: tail)
      have hw' : world' =
          { primaryHome := world.primaryHome
            berths := fun u =>
              if u ∈ (u₀ :: u₁ :: tail) then
                let b := world.berths u
                let pred := cycleShift (u₀ :: u₁ :: tail).reverse u
                { b with
                  resident         := (world.berths pred).resident
                  expectedResident := (world.berths pred).expectedResident
                  syncPhase        := b.syncPhase + 1 }
              else
                world.berths u } := by
        dsimp [world', stepSavedContour]; rw [hIntFull]; rfl
      unfold essentialRelationsIntactBool at hIntFull
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hIntFull
      rcases hIntFull with ⟨hndFull, hallFull⟩
      rcases finRange_nodup_and_mem full.length with ⟨_, hmemR⟩
      have hResValid : ∀ w ∈ full,
          (world.berths w).resident.isSome = true ∧
          (world.berths w).expectedResident = (world.berths w).resident := by
        intro w hwFull
        rcases exists_index_of_mem full hwFull with ⟨j, hj, hjEq⟩
        have he := hallFull ⟨j, hj⟩ (hmemR ⟨j, hj⟩)
        unfold essentialEdgeIntactBool at he
        simp only [Bool.and_eq_true, beq_iff_eq] at he
        rw [← hjEq]
        exact ⟨he.1.1.1.1.1.1.1, he.1.1.1.1.1.1.2⟩
      change essentialRelationsIntactBool world' (u₀ :: u₁ :: tail) = true
      unfold essentialRelationsIntactBool
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨hndFull, ?_⟩
      intro idx _
      have heOld := hallFull idx (hmemR idx)
      let cur := full[idx.val]'idx.isLt
      let nxt := full[(idx.val + 1) % full.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))
      have hcurMem : cur ∈ (u₀ :: u₁ :: tail) := List.getElem_mem idx.isLt
      have hnxtMem : nxt ∈ (u₀ :: u₁ :: tail) :=
        List.getElem_mem (Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))
      have hu0Mem : u₀ ∈ (u₀ :: u₁ :: tail) := List.Mem.head _
      have hpredMem : cycleShift (u₀ :: u₁ :: tail).reverse cur ∈ full :=
        mem_cycleShift_reverse_of_mem full hndFull hcurMem
      rcases hResValid _ hpredMem with ⟨hpredSome, hpredExp⟩
      change essentialEdgeIntactBool world (world.berths u₀).syncPhase cur nxt = true at heOld
      change essentialEdgeIntactBool world' (world'.berths u₀).syncPhase cur nxt = true
      unfold essentialEdgeIntactBool at heOld ⊢
      rw [hw']
      simp only [hcurMem, hnxtMem, hu0Mem, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at heOld ⊢
      rcases heOld with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hexp⟩, hrdy⟩, hsc⟩, hsn⟩, htg⟩, hne⟩
      refine ⟨⟨⟨⟨⟨⟨⟨hpredSome, hpredExp⟩, hexp⟩, hrdy⟩, ?_⟩, ?_⟩, htg⟩, hne⟩
      · omega
      · omega

theorem advance_stepSavedContour_resident_and_intact {C_init P V K : Nat}
    (world : SavedAgreementWorld C_init P V K)
    (contour : List (Fin C_init))
    (hIntact : EssentialRelationsIntact world contour) :
    ∀ (m : Nat),
      EssentialRelationsIntact (advance (fun w => stepSavedContour w contour) m world) contour ∧
      (∀ u : Fin C_init,
        ((advance (fun w => stepSavedContour w contour) m world).berths u).resident =
          (world.berths (advance (cycleShift contour.reverse) m u)).resident) ∧
      (∀ u ∈ contour,
        ((advance (fun w => stepSavedContour w contour) m world).berths u).syncPhase =
          (world.berths u).syncPhase + m)
  | 0 => ⟨hIntact, fun _ => rfl, fun _ _ => rfl⟩
  | m + 1 => by
    rcases advance_stepSavedContour_resident_and_intact world contour hIntact m with
      ⟨hIntM, hResM, hPhM⟩
    rw [advance_succ (fun w => stepSavedContour w contour) m world]
    generalize hWM : advance (fun w => stepSavedContour w contour) m world = wM
      at hIntM hResM hPhM ⊢
    refine ⟨stepSavedContour_preserves_intact wM contour hIntM, ?_, ?_⟩
    · intro u
      unfold stepSavedContour
      have hBoolM : essentialRelationsIntactBool wM contour = true := hIntM
      rw [hBoolM]
      simp only [↓reduceIte]
      by_cases hu : u ∈ contour
      · simp only [hu, ↓reduceIte]
        rw [hResM (cycleShift contour.reverse u)]
        have hComm : cycleShift contour.reverse (advance (cycleShift contour.reverse) m u) =
            advance (cycleShift contour.reverse) m (cycleShift contour.reverse u) := by
          clear hWM hResM hPhM hBoolM hIntM
          induction m with
          | zero => rfl
          | succ t ih => rw [advance_succ, advance_succ, ih]
        rw [← hComm, ← advance_succ (cycleShift contour.reverse) m u]
      · simp only [hu, ↓reduceIte]
        rw [hResM u]
        have huNotRev : u ∉ contour.reverse := fun hm => hu (List.mem_reverse.mp hm)
        have hFix : advance (cycleShift contour.reverse) (m + 1) u =
            advance (cycleShift contour.reverse) m u := by
          rw [advance_succ]
          have hFixM : advance (cycleShift contour.reverse) m u = u := by
            clear hWM hResM hPhM hBoolM hIntM
            induction m with
            | zero => rfl
            | succ t ih => rw [advance_succ, ih, cycleShift_not_mem contour.reverse u huNotRev]
          rw [hFixM, cycleShift_not_mem contour.reverse u huNotRev]
        rw [hFix]
    · intro u hu
      unfold stepSavedContour
      have hBoolM : essentialRelationsIntactBool wM contour = true := hIntM
      rw [hBoolM]
      simp only [hu, ↓reduceIte]
      rw [hPhM u hu]
      omega

/-- **Theorem 3.1 (Saved Agreement Continuation Correctness, Capacity Safety, Inductive Persistence,
    and Exact `k`-Step Periodic Return):**
    For any `world : SavedAgreementWorld C_init P V K` and `contour : List (Fin C_init)`:
    1. **Always safe (`0 ≤ vesselOccupiedCount ≤ physCap` and `∑ physCap = C_init`):**
       `stepSavedContour` preserves `primaryHome`, `savedWorldOrgOwner`, `physCap` on every
       `v : Fin V` (`∑_v physCap = C_init`), exact carrier multiplicity `carrierSeatCount` for
       every `c : Fin K`, and `occupiedBerthCount`;
    2. **Inductive persistence and `k`-step periodic return under `EssentialRelationsIntact`:**
       whenever `EssentialRelationsIntact world contour` holds:
       - `EssentialRelationsIntact (advance (fun w => stepSavedContour w contour) m world) contour`
         holds for **every** `m : Nat`;
       - on one step (`world' := stepSavedContour world contour`), every `u ∈ contour` receives
         `resident` from `cycleShift contour.reverse u ≠ u` and advances `syncPhase` by `+1`;
       - after `k = contour.length` steps, every physical berth `u : Fin C_init` holds its **exact**
         initial carrier `resident`! -/
theorem saved_contour_step_correctness_safety_and_periodicity {C_init P V K : Nat}
    (world : SavedAgreementWorld C_init P V K)
    (contour : List (Fin C_init)) :
    let world' := stepSavedContour world contour
    (world'.primaryHome = world.primaryHome ∧
     savedWorldOrgOwner world' = savedWorldOrgOwner world ∧
     (toFourAttrPool world').primaryHome = (toFourAttrPool world).primaryHome ∧
     (toFourAttrPool world').orgOwner = (toFourAttrPool world).orgOwner ∧
     sumNatFin (physCap (savedWorldOrgOwner world')) = C_init ∧
     (∀ v : Fin V, vesselOccupiedCount world' v ≤ physCap (savedWorldOrgOwner world') v) ∧
     (∀ c : Fin K, carrierSeatCount world' c = carrierSeatCount world c) ∧
     ((∀ c : Fin K, carrierSeatCount world c = 1) → ∀ c : Fin K, carrierSeatCount world' c = 1) ∧
     occupiedBerthCount world' = occupiedBerthCount world ∧
     occupiedBerthCount world' ≤ C_init) ∧
    (EssentialRelationsIntact world contour →
      (∀ m : Nat,
        EssentialRelationsIntact (advance (fun w => stepSavedContour w contour) m world) contour) ∧
      (∀ u ∈ contour,
        cycleShift contour.reverse u ≠ u ∧
        (world'.berths u).resident = (world.berths (cycleShift contour.reverse u)).resident ∧
        (world'.berths u).syncPhase = (world.berths u).syncPhase + 1) ∧
      (∀ u : Fin C_init,
        ((advance (fun w => stepSavedContour w contour) contour.length world).berths u).resident =
          (world.berths u).resident) ∧
      (∀ u ∈ contour,
        ((advance (fun w => stepSavedContour w contour) contour.length world).berths u).syncPhase =
          (world.berths u).syncPhase + contour.length)) := by
  dsimp only
  have hNdOfOk : essentialRelationsIntactBool world contour = true → contour.Nodup := by
    cases contour with
    | nil => intro h; simp [essentialRelationsIntactBool] at h
    | cons u₀ rest =>
      cases rest with
      | nil => intro h; simp [essentialRelationsIntactBool] at h
      | cons u₁ tail =>
        intro h
        unfold essentialRelationsIntactBool at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.1
  have hOrgEq : savedWorldOrgOwner (stepSavedContour world contour) = savedWorldOrgOwner world := by
    funext u
    unfold savedWorldOrgOwner stepSavedContour
    cases essentialRelationsIntactBool world contour
    · rfl
    · simp only [↓reduceIte]
      by_cases hu : u ∈ contour <;> simp [hu]
  have hPrimEq : (stepSavedContour world contour).primaryHome = world.primaryHome := by
    unfold stepSavedContour
    cases essentialRelationsIntactBool world contour <;> rfl
  have hBijRes : ∀ (pred : Option (Fin K) → Bool),
      countFin (fun u : Fin C_init => pred ((stepSavedContour world contour).berths u).resident) =
        countFin (fun u : Fin C_init => pred (world.berths u).resident) := by
    intro pred
    unfold stepSavedContour
    cases hok : essentialRelationsIntactBool world contour
    · rfl
    · simp only [↓reduceIte]
      have hnd := hNdOfOk hok
      have hndRev : contour.reverse.Nodup := nodup_reverse_of_nodup contour hnd
      have hFunEq : (fun u : Fin C_init =>
          pred ((if u ∈ contour then
              let b := world.berths u
              let predB := cycleShift contour.reverse u
              { b with
                resident := (world.berths predB).resident
                expectedResident := (world.berths predB).expectedResident
                syncPhase := b.syncPhase + 1 }
            else world.berths u).resident)) =
          (fun u : Fin C_init => pred (world.berths (cycleShift contour.reverse u)).resident) := by
        funext u
        by_cases hu : u ∈ contour
        · simp [hu]
        · have huNotRev : u ∉ contour.reverse := fun hm => hu (List.mem_reverse.mp hm)
          simp [hu, cycleShift_not_mem contour.reverse u huNotRev]
      rw [hFunEq]
      have hLeft : ∀ u : Fin C_init, cycleShift contour (cycleShift contour.reverse u) = u := by
        intro u
        have h := cycleShift_reverse_cancel contour.reverse hndRev u
        simpa [List.reverse_reverse] using h
      have hRight := cycleShift_reverse_cancel contour hnd
      exact countFin_bijection_invariant (fun u => pred (world.berths u).resident)
        (cycleShift contour.reverse) (cycleShift contour) hLeft hRight
  have hOccBound : ∀ (w : SavedAgreementWorld C_init P V K),
      occupiedBerthCount w ≤ C_init := by
    intro w
    unfold occupiedBerthCount
    have hLeAll : countFin (fun u : Fin C_init => (w.berths u).resident.isSome) ≤
        countFin (fun _ : Fin C_init => true) :=
      countFin_le_of_imp _ _ (fun _ _ => rfl)
    have hAllEq : ∀ n : Nat, countFin (fun _ : Fin n => true) = n := by
      intro n; induction n with
      | zero => rfl
      | succ m ih => unfold countFin; simp [ih]; omega
    rw [hAllEq C_init] at hLeAll
    exact hLeAll
  refine ⟨⟨hPrimEq, hOrgEq, hPrimEq, hOrgEq,
           by rw [hOrgEq]; exact sumNatFin_countAt _, ?_, ?_, ?_, ?_, hOccBound _⟩, ?_⟩
  · intro v
    unfold vesselOccupiedCount physCap countAt savedWorldOrgOwner
    apply countFin_le_of_imp
    intro u h
    simp only [Bool.and_eq_true] at h
    exact h.1
  · intro c
    exact hBijRes (fun r => r == some c)
  · intro hOne c
    rw [show carrierSeatCount (stepSavedContour world contour) c = carrierSeatCount world c from
      hBijRes (fun r => r == some c)]
    exact hOne c
  · exact hBijRes Option.isSome
  · intro hIntact
    have hAdv := advance_stepSavedContour_resident_and_intact world contour hIntact
    have hnd := hNdOfOk hIntact
    have hndRev : contour.reverse.Nodup := nodup_reverse_of_nodup contour hnd
    refine ⟨fun m => (hAdv m).1, ?_, ?_, fun u hu => (hAdv contour.length).2.2 u hu⟩
    · intro u hu
      have hBool : essentialRelationsIntactBool world contour = true := hIntact
      have hStepU : ((stepSavedContour world contour).berths u) =
          { world.berths u with
            resident := (world.berths (cycleShift contour.reverse u)).resident
            expectedResident := (world.berths (cycleShift contour.reverse u)).expectedResident
            syncPhase := (world.berths u).syncPhase + 1 } := by
        unfold stepSavedContour
        rw [hBool]
        simp [hu]
      rw [hStepU]
      refine ⟨?_, rfl, rfl⟩
      intro hSelfEq
      have hShiftEq := congrArg (cycleShift contour) hSelfEq
      have hCancel : cycleShift contour (cycleShift contour.reverse u) = u := by
        have h := cycleShift_reverse_cancel contour.reverse hndRev u
        simpa [List.reverse_reverse] using h
      rw [hCancel] at hShiftEq
      -- Now `u = cycleShift contour u`, contradicting `cur != nxt` in `EssentialRelationsIntact`!
      cases hcon : contour with
      | nil => rw [hcon] at hBool; simp [essentialRelationsIntactBool] at hBool
      | cons u₀ rest =>
        cases hrest : rest with
        | nil => rw [hcon, hrest] at hBool; simp [essentialRelationsIntactBool] at hBool
        | cons u₁ tail =>
          let full := u₀ :: u₁ :: tail
          have huFull : u ∈ full := by simpa [full, hcon, hrest] using hu
          rcases exists_index_of_mem full huFull with ⟨i, hi, hix⟩
          have hndFull : full.Nodup := by simpa [full, hcon, hrest] using hnd
          have hsh : cycleShift (u₀ :: u₁ :: tail) u =
              full[(i + 1) % full.length]'(Nat.mod_lt _ (by simp [full])) := by
            subst hix; exact cycleShift_getElem full hndFull i hi
          have hBoolFull : essentialRelationsIntactBool world (u₀ :: u₁ :: tail) = true := by
            simpa [hcon, hrest] using hBool
          unfold essentialRelationsIntactBool at hBoolFull
          simp only [Bool.and_eq_true, List.all_eq_true] at hBoolFull
          rcases finRange_nodup_and_mem full.length with ⟨_, hmR⟩
          have he := hBoolFull.2 ⟨i, hi⟩ (hmR ⟨i, hi⟩)
          unfold essentialEdgeIntactBool at he
          simp only [Bool.and_eq_true, bne_iff_ne] at he
          have hne : full[i]'hi ≠ full[(i + 1) % full.length]'(Nat.mod_lt _ (by simp [full])) :=
            he.2
          have hShiftFull : u = cycleShift (u₀ :: u₁ :: tail) u := by
            simpa [hcon, hrest] using hShiftEq
          rw [hsh, ← hix] at hShiftFull
          exact hne hShiftFull
    · intro u
      rw [(hAdv contour.length).2.1 u]
      have hLenEq : contour.length = contour.reverse.length := (List.length_reverse).symm
      rw [hLenEq, cycleShift_period_return contour.reverse hndRev u]

/-- Non-essential external contact with primary form `p : Fin P`:
    records `note` on every physical berth `u` whose immutable `primaryHome u = p` (even if `u`'s
    organizational owner is currently a composite form!) without altering essential contour
    relations. -/
def applyPrimaryContactNote {C_init P V K : Nat}
    (world : SavedAgreementWorld C_init P V K)
    (p : Fin P) (note : Nat) : SavedAgreementWorld C_init P V K :=
  { primaryHome := world.primaryHome
    berths := fun u =>
      if world.primaryHome u = p then
        { world.berths u with externalNote := note }
      else
        world.berths u }

/-- Update a single physical berth `u₀` via `f`. -/
def updateSingleBerth {C_init P V K : Nat}
    (world : SavedAgreementWorld C_init P V K)
    (u₀ : Fin C_init)
    (f : SavedBerthState C_init V K → SavedBerthState C_init V K) :
    SavedAgreementWorld C_init P V K :=
  { primaryHome := world.primaryHome
    berths := fun u => if u = u₀ then f (world.berths u) else world.berths u }

theorem stepSavedContour_blocked_of_false {C_init P V K : Nat}
    (world : SavedAgreementWorld C_init P V K)
    (contour : List (Fin C_init))
    (hf : essentialRelationsIntactBool world contour = false) :
    stepSavedContour world contour = world := by
  unfold stepSavedContour
  rw [hf]
  rfl

/-- **Theorem 3.2 (Separation of Non-Essential Primary Contacts vs Essential Perturbations):**
    1. **Non-essential contact through `primaryHome` preserves `EssentialRelationsIntact`:**
       `applyPrimaryContactNote world p note` updates `externalNote := note` on every physical
       berth `u` with `world.primaryHome u = p` (showing primary vessels remain externally
       contactable inside composite forms) while keeping
       `essentialRelationsIntactBool (applyPrimaryContactNote world p note) contour = essentialRelationsIntactBool world contour`;
    2. **Any essential perturbation on `u₀ ∈ contour` invalidates `EssentialRelationsIntact` and
       blocks unconfirmed continuation:** whenever `EssentialRelationsIntact world contour` holds and
       `u₀ ∈ contour`, modifying `nextTargetBerth` to `t ≠ some (cycleShift contour u₀)`, dropping
       `readyForTurn := false`, changing `orgOwner` to `v' ≠ (world.berths u₀).orgOwner`, vacating
       `resident := none`, or shifting `u₀`'s `syncPhase` by `δ > 0` strictly falsifies
       `essentialRelationsIntactBool` (`= false`) and blocks `stepSavedContour` (`= world'`). -/
theorem saved_agreement_essential_vs_nonessential_contacts {C_init P V K : Nat}
    (world : SavedAgreementWorld C_init P V K)
    (contour : List (Fin C_init))
    (p : Fin P) (note : Nat) :
    ((∀ u : Fin C_init, world.primaryHome u = p →
        ((applyPrimaryContactNote world p note).berths u).externalNote = note) ∧
     essentialRelationsIntactBool (applyPrimaryContactNote world p note) contour =
       essentialRelationsIntactBool world contour) ∧
    (EssentialRelationsIntact world contour →
      ∀ u₀ ∈ contour,
        (∀ newTarget : Option (Fin C_init),
          newTarget ≠ some (cycleShift contour u₀) →
          let w' := updateSingleBerth world u₀ (fun b => { b with nextTargetBerth := newTarget })
          essentialRelationsIntactBool w' contour = false ∧ stepSavedContour w' contour = w') ∧
        (let w' := updateSingleBerth world u₀ (fun b => { b with readyForTurn := false })
         essentialRelationsIntactBool w' contour = false ∧ stepSavedContour w' contour = w') ∧
        (∀ v' : Fin V, v' ≠ (world.berths u₀).orgOwner →
          let w' := updateSingleBerth world u₀ (fun b => { b with orgOwner := v' })
          essentialRelationsIntactBool w' contour = false ∧ stepSavedContour w' contour = w') ∧
        (∀ newRes : Option (Fin K), newRes ≠ (world.berths u₀).resident →
          let w' := updateSingleBerth world u₀ (fun b => { b with resident := newRes })
          essentialRelationsIntactBool w' contour = false ∧ stepSavedContour w' contour = w') ∧
        (∀ δ : Nat, 0 < δ →
          let w' := updateSingleBerth world u₀ (fun b => { b with syncPhase := b.syncPhase + δ })
          essentialRelationsIntactBool w' contour = false ∧ stepSavedContour w' contour = w')) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro u hp
    dsimp [applyPrimaryContactNote]
    rw [ite_true_eq hp]
  · cases contour with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil => rfl
      | cons b tail =>
        let full := a :: b :: tail
        have hPhaseA : ((applyPrimaryContactNote world p note).berths a).syncPhase =
            (world.berths a).syncPhase := by
          dsimp [applyPrimaryContactNote]
          by_cases ha : world.primaryHome a = p <;> simp [ha]
        have hEdgeEq : ∀ cur nxt : Fin C_init,
            essentialEdgeIntactBool (applyPrimaryContactNote world p note)
              ((applyPrimaryContactNote world p note).berths a).syncPhase cur nxt =
            essentialEdgeIntactBool world (world.berths a).syncPhase cur nxt := by
          intro cur nxt
          rw [hPhaseA]
          unfold essentialEdgeIntactBool applyPrimaryContactNote
          by_cases hc : world.primaryHome cur = p <;>
            by_cases hn : world.primaryHome nxt = p <;>
            simp [hc, hn]
        unfold essentialRelationsIntactBool
        simp only [hEdgeEq]
  · intro hIntact u₀ hu₀
    unfold EssentialRelationsIntact at hIntact
    cases hcon : contour with
    | nil => rw [hcon] at hIntact; simp [essentialRelationsIntactBool] at hIntact
    | cons a rest =>
      cases hrest : rest with
      | nil => rw [hcon, hrest] at hIntact; simp [essentialRelationsIntactBool] at hIntact
      | cons b tail =>
        let full := a :: b :: tail
        have hIntFull : essentialRelationsIntactBool world (a :: b :: tail) = true := by
          simpa [hcon, hrest] using hIntact
        unfold essentialRelationsIntactBool at hIntFull
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hIntFull
        rcases hIntFull with ⟨hndFull, hallFull⟩
        rcases finRange_nodup_and_mem full.length with ⟨_, hmR⟩
        have huFull : u₀ ∈ full := by simpa [full, hcon, hrest] using hu₀
        rcases exists_index_of_mem full huFull with ⟨i, hi, hix⟩
        have heOld := hallFull ⟨i, hi⟩ (hmR ⟨i, hi⟩)
        let nxt := full[(i + 1) % full.length]'(Nat.mod_lt _ (by simp [full]))
        have hsh : cycleShift (a :: b :: tail) u₀ = nxt := by
          subst hix; exact cycleShift_getElem full hndFull i hi
        have hneCurNxt : u₀ ≠ nxt := by
          unfold essentialEdgeIntactBool at heOld
          simp only [Bool.and_eq_true, bne_iff_ne] at heOld
          rw [← hix]; exact heOld.2
        have hExpResOld : (world.berths u₀).expectedResident = (world.berths u₀).resident := by
          unfold essentialEdgeIntactBool at heOld
          simp only [Bool.and_eq_true, beq_iff_eq] at heOld
          rw [← hix]; exact heOld.1.1.1.1.1.1.2
        have hExpOld : (world.berths u₀).expectedOwner = some (world.berths u₀).orgOwner := by
          unfold essentialEdgeIntactBool at heOld
          simp only [Bool.and_eq_true, beq_iff_eq] at heOld
          rw [← hix]; exact heOld.1.1.1.1.1.2
        have hSyncCur : (world.berths u₀).syncPhase = (world.berths a).syncPhase := by
          unfold essentialEdgeIntactBool at heOld
          simp only [Bool.and_eq_true, beq_iff_eq] at heOld
          rw [← hix]; exact heOld.1.1.1.2
        have hSyncNxt : (world.berths nxt).syncPhase = (world.berths a).syncPhase := by
          unfold essentialEdgeIntactBool at heOld
          simp only [Bool.and_eq_true, beq_iff_eq] at heOld
          exact heOld.1.1.2
        -- Helper: if edge `i` is `false` in `w'`, `essentialRelationsIntactBool w' (a :: b :: tail) = false`
        have falsifyViaEdgeI :
            ∀ (w' : SavedAgreementWorld C_init P V K),
              essentialEdgeIntactBool w' (w'.berths a).syncPhase (full[i]'hi) nxt = false →
              essentialRelationsIntactBool w' (a :: b :: tail) = false ∧
                stepSavedContour w' (a :: b :: tail) = w' := by
          intro w' hEdgeFalse
          have hFalse : essentialRelationsIntactBool w' (a :: b :: tail) = false := by
            unfold essentialRelationsIntactBool
            apply Bool.eq_false_iff.mpr
            intro hTrue
            simp only [Bool.and_eq_true, List.all_eq_true] at hTrue
            have hiTrue := hTrue.2 ⟨i, hi⟩ (hmR ⟨i, hi⟩)
            dsimp only at hiTrue
            rw [hEdgeFalse] at hiTrue
            nomatch hiTrue
          exact ⟨hFalse, stepSavedContour_blocked_of_false w' (a :: b :: tail) hFalse⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro newTarget hneTarget
          dsimp only
          apply falsifyViaEdgeI
          unfold essentialEdgeIntactBool updateSingleBerth
          rw [hix]
          simp only [↓reduceIte]
          rw [hsh] at hneTarget
          rw [beq_false_of_ne hneTarget]
          simp
        · dsimp only
          apply falsifyViaEdgeI
          unfold essentialEdgeIntactBool updateSingleBerth
          rw [hix]
          simp
        · intro v' hvNe
          dsimp only
          apply falsifyViaEdgeI
          unfold essentialEdgeIntactBool updateSingleBerth
          rw [hix]
          simp only [↓reduceIte]
          have hExpNe : (world.berths u₀).expectedOwner ≠ some v' := by
            rw [hExpOld]
            intro hEq; injection hEq with hEqV; exact hvNe hEqV.symm
          rw [beq_false_of_ne hExpNe]
          simp
        · intro newRes hneRes
          dsimp only
          apply falsifyViaEdgeI
          unfold essentialEdgeIntactBool updateSingleBerth
          rw [hix]
          simp only [↓reduceIte]
          have hExpResNe : (world.berths u₀).expectedResident ≠ newRes := by
            rw [hExpResOld]; exact Ne.symm hneRes
          rw [beq_false_of_ne hExpResNe]
          simp
        · intro δ hδPos
          dsimp only
          apply falsifyViaEdgeI
          unfold essentialEdgeIntactBool updateSingleBerth
          rw [hix]
          have hNxtNeU : nxt ≠ u₀ := Ne.symm hneCurNxt
          simp only [↓reduceIte, ite_false_eq hNxtNeU]
          by_cases haEq : a = u₀
          · subst haEq
            simp only [↓reduceIte]
            have hPhNe : (world.berths nxt).syncPhase ≠ (world.berths a).syncPhase + δ := by
              rw [hSyncNxt]; omega
            rw [beq_false_of_ne hPhNe]
            simp
          · simp only [ite_false_eq haEq]
            have hPhNe : (world.berths u₀).syncPhase + δ ≠ (world.berths a).syncPhase := by
              rw [hSyncCur]; omega
            rw [beq_false_of_ne hPhNe]
            simp

/-- Pairwise physical-berth disjointness of a list of saved periodic contours. -/
def PairwiseDisjointContours {C_init : Nat} : List (List (Fin C_init)) → Prop
  | [] => True
  | c :: rest =>
    (∀ c' ∈ rest, ∀ u : Fin C_init, u ∈ c → u ∉ c') ∧
    PairwiseDisjointContours rest

/-- Count of contours in `contours` whose `EssentialRelationsIntact` check is currently `false`. -/
def brokenContourCount {C_init P V K : Nat} :
    SavedAgreementWorld C_init P V K → List (List (Fin C_init)) → Nat
  | _, [] => 0
  | w, c :: rest =>
    (if essentialRelationsIntactBool w c then 0 else 1) + brokenContourCount w rest

/-- Local re-coordination of a single target contour `c_target`, touching **only** physical berths
    `u ∈ c_target` and leaving all `u ∉ c_target` untouched. -/
def recoordinateSavedContour {C_init P V K : Nat}
    (world : SavedAgreementWorld C_init P V K)
    (c_target : List (Fin C_init))
    (newPhase : Nat) : SavedAgreementWorld C_init P V K :=
  { primaryHome := world.primaryHome
    berths := fun u =>
      if u ∈ c_target then
        let b := world.berths u
        { b with
          expectedResident := b.resident
          expectedOwner    := some b.orgOwner
          nextTargetBerth  := some (cycleShift c_target u)
          readyForTurn     := true
          syncPhase        := newPhase }
      else
        world.berths u }

theorem essentialRelationsIntactBool_frame {C_init P V K : Nat}
    (w₁ w₂ : SavedAgreementWorld C_init P V K)
    (c : List (Fin C_init))
    (hSame : ∀ u ∈ c, w₁.berths u = w₂.berths u) :
    essentialRelationsIntactBool w₁ c = essentialRelationsIntactBool w₂ c := by
  cases c with
  | nil => rfl
  | cons u₀ rest =>
    cases rest with
    | nil => rfl
    | cons u₁ tail =>
      let full := u₀ :: u₁ :: tail
      have hu₀ : w₁.berths u₀ = w₂.berths u₀ := hSame u₀ (List.Mem.head _)
      dsimp only [essentialRelationsIntactBool]
      rw [hu₀]
      congr 1
      apply congrArg (fun p => (List.finRange full.length).all p)
      funext idx
      have hcMem : full[idx.val]'idx.isLt ∈ full := List.getElem_mem idx.isLt
      have hnMem : full[(idx.val + 1) % full.length]'(Nat.mod_lt _ (by simp [full])) ∈ full :=
        List.getElem_mem (Nat.mod_lt _ (by simp [full]))
      unfold essentialEdgeIntactBool
      rw [hSame _ hcMem, hSame _ hnMem]

theorem brokenContourCount_congr {C_init P V K : Nat}
    (w₁ w₂ : SavedAgreementWorld C_init P V K) :
    ∀ (cs : List (List (Fin C_init))),
      (∀ c ∈ cs, essentialRelationsIntactBool w₁ c = essentialRelationsIntactBool w₂ c) →
      brokenContourCount w₁ cs = brokenContourCount w₂ cs
  | [], _ => rfl
  | c :: cs, h => by
    dsimp [brokenContourCount]
    rw [h c (List.Mem.head _),
        brokenContourCount_congr w₁ w₂ cs (fun c' hm => h c' (List.Mem.tail c hm))]

theorem brokenContourCount_le_touched {C_init P V K : Nat}
    (world world' : SavedAgreementWorld C_init P V K) :
    ∀ (contours : List (List (Fin C_init)))
      (touched : Fin C_init → Bool),
      PairwiseDisjointContours contours →
      (∀ c ∈ contours, essentialRelationsIntactBool world c = true) →
      (∀ u : Fin C_init, touched u = false → world'.berths u = world.berths u) →
      brokenContourCount world' contours ≤ countFin touched
  | [], _, _, _, _ => Nat.zero_le _
  | c :: rest, touched, ⟨hDisjHead, hDisjRest⟩, hAllOk, hFrame => by
    dsimp [brokenContourCount]
    have hOkC : essentialRelationsIntactBool world c = true := hAllOk c (List.Mem.head _)
    have hOkRest : ∀ c' ∈ rest, essentialRelationsIntactBool world c' = true :=
      fun c' hm => hAllOk c' (List.Mem.tail c hm)
    by_cases hcOk' : essentialRelationsIntactBool world' c = true
    · rw [hcOk']
      simp only [↓reduceIte, Nat.zero_add]
      exact brokenContourCount_le_touched world world' rest touched hDisjRest hOkRest hFrame
    · have hcFalse : essentialRelationsIntactBool world' c = false :=
        Bool.eq_false_iff.mpr hcOk'
      rw [hcFalse]
      simp only [Bool.false_eq_true, ↓reduceIte]
      -- Since `c` changed from `true` to `false`, some `u₀ ∈ c` must have `touched u₀ = true`!
      have hExistsTouched : ∃ u₀ ∈ c, touched u₀ = true := by
        by_cases hex : ∃ u₀ ∈ c, touched u₀ = true
        · exact hex
        · exfalso
          have hAllUntouched : ∀ u ∈ c, world'.berths u = world.berths u := by
            intro u hu
            cases ht : touched u
            · exact hFrame u ht
            · exact absurd ⟨u, hu, ht⟩ hex
          have hEq := essentialRelationsIntactBool_frame world' world c hAllUntouched
          rw [hOkC] at hEq
          exact hcOk' hEq
      rcases hExistsTouched with ⟨u₀, hu₀Mem, hu₀Touch⟩
      let touchedRest : Fin C_init → Bool := fun u => touched u && (u != u₀)
      have hFrameRest : ∀ c' ∈ rest, ∀ u ∈ c', touchedRest u = false →
          world'.berths u = world.berths u := by
        intro c' hc' u hu htr
        have huNe : u ≠ u₀ := fun he => by
          subst he; exact hDisjHead c' hc' u hu₀Mem hu
        dsimp [touchedRest] at htr
        rw [bne_iff_ne.mpr huNe, Bool.and_true] at htr
        exact hFrame u htr
      -- Build an auxiliary world `worldRest` agreeing with `world'` on all `c' ∈ rest` and with
      -- `world` at `u₀` so `touchedRest` frames `worldRest` vs `world` globally!
      let worldRest : SavedAgreementWorld C_init P V K :=
        { primaryHome := world.primaryHome
          berths := fun u => if u = u₀ then world.berths u else world'.berths u }
      have hFrameGlobalRest : ∀ u : Fin C_init, touchedRest u = false →
          worldRest.berths u = world.berths u := by
        intro u htr
        dsimp [worldRest]
        by_cases hu : u = u₀
        · rw [ite_true_eq hu]
        · rw [ite_false_eq hu]
          dsimp [touchedRest] at htr
          rw [bne_iff_ne.mpr hu, Bool.and_true] at htr
          exact hFrame u htr
      have hSameOnRest : ∀ c' ∈ rest,
          essentialRelationsIntactBool world' c' = essentialRelationsIntactBool worldRest c' := by
        intro c' hc'
        apply essentialRelationsIntactBool_frame
        intro u hu
        have huNe : u ≠ u₀ := fun he => by
          subst he; exact hDisjHead c' hc' u hu₀Mem hu
        dsimp [worldRest]
        rw [ite_false_eq huNe]
      have hBrokenEq : brokenContourCount world' rest = brokenContourCount worldRest rest :=
        brokenContourCount_congr world' worldRest rest hSameOnRest
      have ih := brokenContourCount_le_touched world worldRest rest touchedRest
        hDisjRest hOkRest hFrameGlobalRest
      rw [← hBrokenEq] at ih
      -- Split `touched u = touchedRest u || (touched u && (u == u₀))`:
      let pU0 : Fin C_init → Bool := fun u => touched u && (u == u₀)
      have hDisjTouch : ∀ u : Fin C_init, touchedRest u = true → pU0 u = false := by
        intro u ht
        dsimp [touchedRest, pU0] at ht ⊢
        unfold bne at ht
        cases htu : touched u <;> cases hu0 : (u == u₀) <;> simp [htu, hu0] at ht ⊢
      have hSplitTouch : countFin touched = countFin touchedRest + countFin pU0 := by
        rw [← countFin_disjoint_or touchedRest pU0 hDisjTouch]
        apply countFin_ext
        intro u
        dsimp [touchedRest, pU0]
        unfold bne
        cases (touched u) <;> cases (u == u₀) <;> rfl
      have hpU0Pos : 1 ≤ countFin pU0 := by
        apply countFin_pos_of_true pU0 u₀
        dsimp [pU0]; simp [hu₀Touch]
      omega

/-- **Theorem 3.3 (Causal Locality of Saved Agreement and Local Re-Coordination —
    `Coordination Work ~ Changed Essential Relations`):**
    1. **Exact contour frame:** `essentialRelationsIntactBool` depends exclusively on `berths u`
       for `u ∈ c`;
    2. **Disjoint-family locality and bounded invalidation:** for **any** finite family `contours`
       of pairwise berth-disjoint saved contours (`PairwiseDisjointContours contours`) initially
       intact in `world`, and any perturbation `world'` supported on `touched : Fin C_init → Bool`
       (`∀ u, touched u = false → world'.berths u = world.berths u`):
       - every contour `c ∈ contours` disjoint from `touched` (`∀ u ∈ c, touched u = false`) keeps
         `EssentialRelationsIntact world' c` without re-coordination;
       - the number of invalidated contours satisfies
         `brokenContourCount world' contours ≤ countFin touched` (independent of `C_init` and of
         total saved-period count `contours.length`); in particular, a single-berth perturbation
         (`updateSingleBerth world u₀ f`) invalidates **at most `1`** contour (`≤ 1`)!
    3. **Local re-coordination isolation:** `recoordinateSavedContour world' c_target newPhase`
       restores `EssentialRelationsIntact` on `c_target` (whenever `2 ≤ c_target.length`,
       `c_target.Nodup`, and every `u ∈ c_target` holds a carrier) while leaving every disjoint
       contour `c_other` (`∀ u ∈ c_other, u ∉ c_target`) completely untouched! -/
theorem saved_agreement_causal_locality_of_recoordination {C_init P V K : Nat}
    (world world' : SavedAgreementWorld C_init P V K)
    (contours : List (List (Fin C_init)))
    (touched : Fin C_init → Bool)
    (u₀ : Fin C_init)
    (f : SavedBerthState C_init V K → SavedBerthState C_init V K)
    (c_target c_other : List (Fin C_init))
    (newPhase : Nat) :
    ((∀ u ∈ c_other, world'.berths u = world.berths u) →
      essentialRelationsIntactBool world' c_other = essentialRelationsIntactBool world c_other) ∧
    (PairwiseDisjointContours contours →
      (∀ c ∈ contours, EssentialRelationsIntact world c) →
      (∀ u : Fin C_init, touched u = false → world'.berths u = world.berths u) →
      (∀ c ∈ contours, (∀ u ∈ c, touched u = false) → EssentialRelationsIntact world' c) ∧
      brokenContourCount world' contours ≤ countFin touched) ∧
    (PairwiseDisjointContours contours →
      (∀ c ∈ contours, EssentialRelationsIntact world c) →
      brokenContourCount (updateSingleBerth world u₀ f) contours ≤ 1) ∧
    ((∀ u ∈ c_other, u ∉ c_target) →
      essentialRelationsIntactBool (recoordinateSavedContour world' c_target newPhase) c_other =
        essentialRelationsIntactBool world' c_other) ∧
    (2 ≤ c_target.length → c_target.Nodup →
      (∀ u ∈ c_target, (world'.berths u).resident.isSome = true) →
      EssentialRelationsIntact (recoordinateSavedContour world' c_target newPhase) c_target) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hSame
    exact essentialRelationsIntactBool_frame world' world c_other hSame
  · intro hDisj hAllIntact hFrame
    refine ⟨?_, brokenContourCount_le_touched world world' contours touched hDisj hAllIntact hFrame⟩
    intro c hcMem hUntouched
    unfold EssentialRelationsIntact
    rw [essentialRelationsIntactBool_frame world' world c (fun u hu => hFrame u (hUntouched u hu))]
    exact hAllIntact c hcMem
  · intro hDisj hAllIntact
    let singleTouched : Fin C_init → Bool := fun u => u == u₀
    have hFrame1 : ∀ u : Fin C_init, singleTouched u = false →
        (updateSingleBerth world u₀ f).berths u = world.berths u := by
      intro u hf
      have hne : u ≠ u₀ := fun he => by subst he; simp [singleTouched] at hf
      dsimp [updateSingleBerth]
      exact ite_false_eq hne _ _
    have hBound := brokenContourCount_le_touched world (updateSingleBerth world u₀ f)
      contours singleTouched hDisj hAllIntact hFrame1
    have hCountLe1 : countFin singleTouched ≤ 1 :=
      countFin_le_one_of_unique singleTouched (fun a b ha hb =>
        (beq_iff_eq.mp ha).trans (beq_iff_eq.mp hb).symm)
    omega
  · intro hDisjOther
    apply essentialRelationsIntactBool_frame
    intro u huOther
    dsimp [recoordinateSavedContour]
    exact ite_false_eq (hDisjOther u huOther) _ _
  · intro hLen2 hNd hSome
    unfold EssentialRelationsIntact
    cases hc : c_target with
    | nil => rw [hc] at hLen2; simp at hLen2
    | cons a rest =>
      cases hrest : rest with
      | nil => rw [hc, hrest] at hLen2; simp at hLen2
      | cons b tail =>
        let full := a :: b :: tail
        have hndFull : full.Nodup := by simpa [full, hc, hrest] using hNd
        change essentialRelationsIntactBool
          (recoordinateSavedContour world' (a :: b :: tail) newPhase) (a :: b :: tail) = true
        unfold essentialRelationsIntactBool
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        refine ⟨hndFull, ?_⟩
        intro idx _
        have hidxLt : idx.val < full.length := idx.isLt
        let cur := full[idx.val]'hidxLt
        let nxt := full[(idx.val + 1) % full.length]'(Nat.mod_lt _ (by simp [full]))
        have hcMem : cur ∈ full := List.getElem_mem hidxLt
        have hnMem : nxt ∈ full := List.getElem_mem (Nat.mod_lt _ (by simp [full]))
        have haMem : a ∈ full := List.Mem.head _
        have hcurSome : (world'.berths cur).resident.isSome = true := by
          apply hSome cur; simpa [full, hc, hrest] using hcMem
        have hsh : cycleShift full cur = nxt :=
          cycleShift_getElem full hndFull idx.val hidxLt
        have hneIdx : idx.val ≠ (idx.val + 1) % full.length := by
          have hlenGe2 : 2 ≤ full.length := by simp [full]
          by_cases hlast : idx.val + 1 = full.length
          · rw [hlast, Nat.mod_self]; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hneCurNxt : cur ≠ nxt := by
          intro hEq
          have hIdxEq := nodup_getElem_inj hndFull idx.val ((idx.val + 1) % full.length)
            hidxLt (Nat.mod_lt _ (Nat.zero_lt_succ _)) hEq
          exact hneIdx hIdxEq
        change essentialEdgeIntactBool
          (recoordinateSavedContour world' full newPhase)
          ((recoordinateSavedContour world' full newPhase).berths a).syncPhase
          cur nxt = true
        unfold essentialEdgeIntactBool recoordinateSavedContour
        simp only [hcMem, hnMem, haMem, ↓reduceIte]
        simp [hcurSome, hsh, hneCurNxt]

-- ============================================================================
-- 3.4 Conditional Efficiency Criterion `η = N_commit / W_total` & Break-Even
-- ============================================================================

/-- Exact positive-budget integer cross-multiplication comparison of commitment efficiency
    `η₁ = N₁ / W₁ < η₂ = N₂ / W₂` (`0%` floating-point arithmetic):
    requires positive denominators `0 < W₁` and `0 < W₂` together with `N₁ * W₂ < N₂ * W₁`. -/
def effLt (N₁ W₁ N₂ W₂ : Nat) : Prop :=
  0 < W₁ ∧ 0 < W₂ ∧ N₁ * W₂ < N₂ * W₁

theorem effLt_trans {N₁ W₁ N₂ W₂ N₃ W₃ : Nat}
    (h12 : effLt N₁ W₁ N₂ W₂)
    (h23 : effLt N₂ W₂ N₃ W₃) :
    effLt N₁ W₁ N₃ W₃ := by
  rcases h12 with ⟨hW₁, hW₂, hLt12⟩
  rcases h23 with ⟨_, hW₃, hLt23⟩
  refine ⟨hW₁, hW₃, ?_⟩
  by_cases hGe : N₃ * W₁ ≤ N₁ * W₃
  · exfalso
    have hA : (N₁ * W₂) * W₃ < (N₂ * W₁) * W₃ := Nat.mul_lt_mul_of_pos_right hLt12 hW₃
    have hB : W₁ * (N₂ * W₃) ≤ W₁ * (N₃ * W₂) :=
      Nat.mul_le_mul_left W₁ (Nat.le_of_lt hLt23)
    have hLtChain : (N₁ * W₃) * W₂ < (N₃ * W₁) * W₂ := by grind
    have hLeChain : (N₃ * W₁) * W₂ ≤ (N₁ * W₃) * W₂ := Nat.mul_le_mul_right W₂ hGe
    omega
  · omega

/-- **Theorem 3.4 (Non-Tautological Bridge between `E(n) = n * (w₀ - w₁) - C` and Positive-Budget
    Integer Commitment Efficiency `η = N_commit / W_total`):**
    Comparing `n` completed commitments without saved composite agreement (`N₁ = n, W₁ = n * w₀`)
    against `n` completed commitments with saved composite agreement (`N₂ = n, W₂ = C + n * w₁`)
    for **arbitrary** explicit cost parameters `w₀, w₁, C, n : Nat`:
    1. **Strict order & positive-denominator laws:** `effLt` rejects zero denominators
       (`¬ effLt N₁ 0 N₂ W₂` and `¬ effLt N₁ W₁ N₂ 0`) and is irreflexive, asymmetric, and
       transitive;
    2. **Universal unfiltered equivalence (no sign assumption on `w₀, w₁`):**
       `effLt n (n * w₀) n (C + n * w₁) ↔ (0 < n ∧ 0 < C + n * w₁ ∧ 0 < netCausalSavings (w₀ : Int) (w₁ : Int) (C : Int) n)`;
    3. **Non-tautological negative regime (`w₀ ≤ w₁`):** if per-cycle continuation with the saved
       form is no cheaper than baseline (`w₀ ≤ w₁`), then for **every** `C, n : Nat`,
       `netCausalSavings (w₀ : Int) (w₁ : Int) (C : Int) n ≤ 0` and
       `¬ effLt n (n * w₀) n (C + n * w₁)`;
    4. **Conditional positive payoff regime (`w₁ < w₀` with positive saved-regime work
       `0 < C ∨ 0 < w₁`):** for **every** `n : Nat`:
       `effLt n (n * w₀) n (C + n * w₁) ↔ 0 < netCausalSavings (w₀ : Int) (w₁ : Int) (C : Int) n`
       and
       `effLt n (n * w₀) n (C + n * w₁) ↔ breakEvenN w₀ w₁ C ≤ n`. -/
theorem conditional_efficiency_criterion_and_break_even_bridge
    (w₀ w₁ C n : Nat) :
    let E := netCausalSavings (w₀ : Int) (w₁ : Int) (C : Int) n
    ((∀ N₁ N₂ W : Nat, ¬ effLt N₁ 0 N₂ W ∧ ¬ effLt N₁ W N₂ 0) ∧
     (∀ N W : Nat, ¬ effLt N W N W) ∧
     (∀ N₁ W₁ N₂ W₂ : Nat, effLt N₁ W₁ N₂ W₂ → ¬ effLt N₂ W₂ N₁ W₁) ∧
     (∀ N₁ W₁ N₂ W₂ N₃ W₃ : Nat,
       effLt N₁ W₁ N₂ W₂ → effLt N₂ W₂ N₃ W₃ → effLt N₁ W₁ N₃ W₃)) ∧
    (effLt n (n * w₀) n (C + n * w₁) ↔ (0 < n ∧ 0 < C + n * w₁ ∧ 0 < E)) ∧
    (w₀ ≤ w₁ → E ≤ 0 ∧ ¬ effLt n (n * w₀) n (C + n * w₁)) ∧
    (w₁ < w₀ → (0 < C ∨ 0 < w₁) →
      (effLt n (n * w₀) n (C + n * w₁) ↔ 0 < E) ∧
      (effLt n (n * w₀) n (C + n * w₁) ↔ breakEvenN w₀ w₁ C ≤ n)) := by
  dsimp only
  have hOrder :
      (∀ N₁ N₂ W : Nat, ¬ effLt N₁ 0 N₂ W ∧ ¬ effLt N₁ W N₂ 0) ∧
      (∀ N W : Nat, ¬ effLt N W N W) ∧
      (∀ N₁ W₁ N₂ W₂ : Nat, effLt N₁ W₁ N₂ W₂ → ¬ effLt N₂ W₂ N₁ W₁) ∧
      (∀ N₁ W₁ N₂ W₂ N₃ W₃ : Nat,
        effLt N₁ W₁ N₂ W₂ → effLt N₂ W₂ N₃ W₃ → effLt N₁ W₁ N₃ W₃) :=
    ⟨fun _ _ _ => ⟨fun h => by unfold effLt at h; omega, fun h => by unfold effLt at h; omega⟩,
     fun _ _ h => by unfold effLt at h; omega,
     fun _ _ _ _ h1 h2 => by unfold effLt at h1 h2; omega,
     fun _ _ _ _ _ _ h12 h23 => effLt_trans h12 h23⟩
  have hUniv : effLt n (n * w₀) n (C + n * w₁) ↔
      (0 < n ∧ 0 < C + n * w₁ ∧ 0 < netCausalSavings (w₀ : Int) (w₁ : Int) (C : Int) n) := by
    unfold effLt netCausalSavings
    cases n with
    | zero =>
      simp
    | succ k =>
      have hnPos : 0 < k + 1 := Nat.zero_lt_succ k
      constructor
      · rintro ⟨_, hW₂, hLt⟩
        have hCancel : C + (k + 1) * w₁ < (k + 1) * w₀ :=
          Nat.lt_of_mul_lt_mul_left hLt
        have hCast : ((C + (k + 1) * w₁ : Nat) : Int) < (((k + 1) * w₀ : Nat) : Int) :=
          Int.ofNat_lt.mpr hCancel
        simp only [Int.natCast_add, Int.natCast_mul] at hCast
        exact ⟨hnPos, hW₂, by grind⟩
      · rintro ⟨_, hW₂, hEPos⟩
        have hIntLt : (C : Int) + ((k + 1 : Nat) : Int) * (w₁ : Int) <
            ((k + 1 : Nat) : Int) * (w₀ : Int) := by grind
        have hNatLt : C + (k + 1) * w₁ < (k + 1) * w₀ := by
          apply Int.ofNat_lt.mp
          simpa [Int.natCast_add, Int.natCast_mul] using hIntLt
        have hW₁ : 0 < (k + 1) * w₀ := by omega
        exact ⟨hW₁, hW₂, Nat.mul_lt_mul_of_pos_left hNatLt hnPos⟩
  refine ⟨hOrder, hUniv, ?_, ?_⟩
  · intro hGe
    have hNonPos : netCausalSavings (w₀ : Int) (w₁ : Int) (C : Int) n ≤ 0 := by
      unfold netCausalSavings
      have hDiffNonPos : (w₀ : Int) - (w₁ : Int) ≤ 0 := by omega
      have hProdNonPos : (n : Int) * ((w₀ : Int) - (w₁ : Int)) ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hDiffNonPos
      omega
    refine ⟨hNonPos, ?_⟩
    intro hEff
    have hPos := (hUniv.mp hEff).2.2
    omega
  · intro hwLt hPosWork
    have hPayoff := memory_payoff_strict_monotone_and_exact_break_even w₀ w₁ C n 0 0 hwLt
    dsimp only at hPayoff
    have hBreakIff : 0 < netCausalSavings (w₀ : Int) (w₁ : Int) (C : Int) n ↔
        breakEvenN w₀ w₁ C ≤ n := hPayoff.2.2.2.1
    have hBreakPos : 1 ≤ breakEvenN w₀ w₁ C := Nat.le_add_left 1 (C / (w₀ - w₁))
    have hEffIffE : effLt n (n * w₀) n (C + n * w₁) ↔
        0 < netCausalSavings (w₀ : Int) (w₁ : Int) (C : Int) n := by
      rw [hUniv]
      refine ⟨fun h => h.2.2, fun hE => ?_⟩
      have hnGe1 : 1 ≤ n := by have := hBreakIff.mp hE; omega
      have hW₂Pos : 0 < C + n * w₁ := by
        rcases hPosWork with hC | hw1
        · omega
        · have : 1 * 1 ≤ n * w₁ := Nat.mul_le_mul hnGe1 hw1
          omega
      exact ⟨by omega, hW₂Pos, hE⟩
    exact ⟨hEffIffE, hEffIffE.trans hBreakIff⟩

/-- General unequal-commitment form (`N₁` baseline commitments at `W₁ = N₁ * w₀` with `0 < N₁` vs
    `N₂` saved-agreement commitments at `W₂ = C + N₂ * w₁`):
    `effLt N₁ W₁ N₂ W₂` requires positive work budgets (`0 < N₁ * w₀` and `0 < C + N₂ * w₁`),
    cancels `N₁ > 0`, and under `w₁ < w₀` with `0 < C ∨ 0 < w₁` is equivalent to
    `breakEvenN w₀ w₁ C ≤ N₂` (while impossible whenever `w₀ ≤ w₁`). -/
theorem conditional_efficiency_distinct_commitments
    (w₀ w₁ C N₁ N₂ : Nat) (hN₁ : 0 < N₁) :
    let E₂ := netCausalSavings (w₀ : Int) (w₁ : Int) (C : Int) N₂
    (effLt N₁ (N₁ * w₀) N₂ (C + N₂ * w₁) ↔ (0 < C + N₂ * w₁ ∧ 0 < E₂)) ∧
    (w₀ ≤ w₁ → ¬ effLt N₁ (N₁ * w₀) N₂ (C + N₂ * w₁)) ∧
    (w₁ < w₀ → (0 < C ∨ 0 < w₁) →
      (effLt N₁ (N₁ * w₀) N₂ (C + N₂ * w₁) ↔ breakEvenN w₀ w₁ C ≤ N₂)) := by
  dsimp only
  have hBase := conditional_efficiency_criterion_and_break_even_bridge w₀ w₁ C N₂
  dsimp only at hBase
  have hCore : effLt N₁ (N₁ * w₀) N₂ (C + N₂ * w₁) ↔
      (0 < C + N₂ * w₁ ∧ 0 < netCausalSavings (w₀ : Int) (w₁ : Int) (C : Int) N₂) := by
    unfold effLt netCausalSavings
    have hMulEq : N₂ * (N₁ * w₀) = N₁ * (N₂ * w₀) := by grind
    rw [hMulEq]
    constructor
    · rintro ⟨_, hW₂, hLt⟩
      have hCancel : C + N₂ * w₁ < N₂ * w₀ := Nat.lt_of_mul_lt_mul_left hLt
      have hCast : ((C + N₂ * w₁ : Nat) : Int) < ((N₂ * w₀ : Nat) : Int) :=
        Int.ofNat_lt.mpr hCancel
      simp only [Int.natCast_add, Int.natCast_mul] at hCast
      exact ⟨hW₂, by grind⟩
    · rintro ⟨hW₂, hPos⟩
      have hIntLt : (C : Int) + (N₂ : Int) * (w₁ : Int) < (N₂ : Int) * (w₀ : Int) := by grind
      have hNatLt : C + N₂ * w₁ < N₂ * w₀ := by
        apply Int.ofNat_lt.mp
        simpa [Int.natCast_add, Int.natCast_mul] using hIntLt
      have hW0Pos : 0 < w₀ := by
        cases w₀ with
        | zero => simp at hNatLt
        | succ m => omega
      exact ⟨Nat.mul_pos hN₁ hW0Pos, hW₂, Nat.mul_lt_mul_of_pos_left hNatLt hN₁⟩
  refine ⟨hCore, ?_, ?_⟩
  · intro hGe hEff
    have hLe0 := (hBase.2.2.1 hGe).1
    have hPos := (hCore.mp hEff).2
    omega
  · intro hwLt hPosWork
    have hPayoff := memory_payoff_strict_monotone_and_exact_break_even w₀ w₁ C N₂ 0 0 hwLt
    dsimp only at hPayoff
    have hBreakIff : 0 < netCausalSavings (w₀ : Int) (w₁ : Int) (C : Int) N₂ ↔
        breakEvenN w₀ w₁ C ≤ N₂ := hPayoff.2.2.2.1
    have hBreakPos : 1 ≤ breakEvenN w₀ w₁ C := Nat.le_add_left 1 (C / (w₀ - w₁))
    rw [hCore]
    refine ⟨fun h => hBreakIff.mp h.2, fun hGe => ?_⟩
    have hE2 := hBreakIff.mpr hGe
    have hN2Ge1 : 1 ≤ N₂ := by omega
    have hW₂Pos : 0 < C + N₂ * w₁ := by
      rcases hPosWork with hC | hw1
      · omega
      · have : 1 * 1 ≤ N₂ * w₁ := Nat.mul_le_mul hN2Ge1 hw1
        omega
    exact ⟨hW₂Pos, hE2⟩

end Distinguishability
