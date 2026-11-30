---
title: "Theory of Time"
subtitle: "Space, Matter, and Memory as the Organization of Return Periods (Research Preprint · Version 1.0)"
author: "Amir Tlinov (ORCID: 0009-0009-0745-9141)"
date: "November 2026"
lang: en-US
papersize: a4
geometry: margin=22mm
fontsize: 11pt
colorlinks: true
linkcolor: MidnightBlue
urlcolor: MidnightBlue
citecolor: MidnightBlue
header-includes:
  - \usepackage{booktabs}
  - \usepackage{longtable}
  - \usepackage{array}
  - \usepackage{microtype}
  - \usepackage{fancyhdr}
  - \setlength{\emergencystretch}{3em}
  - \renewcommand{\arraystretch}{1.22}
  - \pagestyle{fancy}
  - \fancyhf{}
  - \fancyhead[L]{\small Amir Tlinov — Theory of Time (Version 1.0)}
  - \fancyhead[R]{\small November 2026 · CC BY 4.0}
  - \fancyfoot[C]{\small\thepage}
  - \renewcommand{\headrulewidth}{0.3pt}
---

## Abstract

This paper introduces the **Theory of Time** as an independent research program—not as a finished "theory of everything," but as a formally grounded discrete framework accompanied by executable computational models and explicitly stated open problems. The program is organized around five foundational propositions: (1) **time is primary** and requires neither external world clocks nor a pre-assigned spatial container; (2) **a period is a continuing organization itself**, rather than a scalar repetition interval ($T(P_1) = T(P_2) \not\Rightarrow P_1 = P_2$); (3) **space is formed by interactions among periods** and is probed through reachability and mutual returns; (4) **memory is the continuing organization of the past**, characterized by the spectrum of admissible future continuations; and (5) **intelligence is the capacity of past and future to jointly form the present** by reorganizing continuation itself.

To prevent spatial curves, rest mass, or reward heuristics from being tacitly smuggled into the axioms, the apparatus is divided into four strict epistemic layers: (I) primary definitions and derivability boundaries of primitives—highlighting the origin of encounterability itself as the deepest open problem; (II) discrete mathematical consequences mechanically verified in `Lean 4` (`33` modules in the `TheoryOfTime` package, `879` theorems with zero `Float`, `sorry`, or custom axioms); (III) computational execution methods—unambiguous phase-return folding $u' = R_{\phi, r}(G_\phi^k(u))$, spinor teleportation $r_n = (n \cdot p) \bmod 2q$ of full period $2q / \gcd(p, 2q)$, clock-free CRT meeting arithmetic, and variable computation depth under conserved physical capacity $C_{\mathrm{total}}(t) = C_{\mathrm{initial}}$; and (IV) ten falsifiable physical and cognitive hypotheses. Released under `CC BY 4.0`.

## 1. Five Core Propositions and Program Architecture

Classical dynamics and contemporary neural architectures place processes inside an externally supplied stage: physical trajectories evolve over pre-assigned coordinates under a global time parameter, while neural models store static floating-point arrays recomputed at every external tick. The **Theory of Time** investigates the inverse construction:

> Time does not exist inside the world; the world is the organization of time.  
> Time forms organization. Organization preserves itself as memory. Memory continues itself as computation. Intelligence transforms the organization of continuation itself.

The program is structured around five propositions:

1. **Time is primary.** Time is the self-continuation of a differentiating process; no external universal clock exists, so processes measure one another directly through mutual coupling and return counts.
2. **A period is an organization, not a number.** The return duration $T(P)$ is only one measurable scalar attribute of a period $P$; distinct organizations of equal duration exhibit distinct interactions and future continuations.
3. **Space is formed by interactions among periods.** Spatial geometry and dimensionality are not postulated in advance; they must arise from reachability and mutual return times.
4. **Memory is the continuing organization of the past.** Past interactions persist within the present as saved coordination among periods, governing which continuations remain admissible.
5. **Intelligence is the capacity of past and future to form the present.** The present is the meeting place of established periods from the past and unclosed continuations of a possible future, reorganizing internal structure without a privileged external dispatcher.

| Conceptual Stage | Meaning within the Research Program |
| :------------------ | :---------------------------------------------------------- |
| **Time** | Self-continuation of a differentiating process |
| **Period ($P$)** | Continuation with return as an integral organization ($T(P_1)=T(P_2) \not\Rightarrow P_1=P_2$) |
| **Nesting** | Continuation of integrities within a higher-order integrity at variable resolution depth |
| **Space** | Emergent geometry of interactions, reachability, and mutual returns ($T_{\mathrm{echo}}$) |
| **Matter** | Persistent self-sustaining organization of coupled return periods |
| **Memory** | Continuing past (saved coordination and admissible continuation spectrum) |
| **Computation** | Transformation of relations across phase returns and targeted unfolding |
| **Consciousness** | Multi-scale periods living within a single encompassing period |
| **Intelligence** | Capacity of future and past together to form and reorganize the present |

The table above represents a **map of authorial intent**, not a chain of already established physical theorems. Methodologically, the program combines **maximal freedom of hypothesis, maximal rigor of verification, and minimal complexity of the fundamental law**: every step is judged both by what phenomenon is obtained and by how many independent rules had to be introduced to obtain it.

## 2. Related Work and Scope of Contribution

Relational conceptions of time, discrete causal order, algebraic machine decomposition, and oscillatory brain hierarchies have rich scientific lineages upon which the present work builds without claiming priority over those general ideas:

- **Relational time and discrete spacetime geometry.** Viewing space and time as orders of coexistence and succession dates back to Leibniz's correspondence with Clarke [@leibniz1717]. In relativistic kinematics, Bondi's $k$-calculus derived Lorentz transformations directly from ratios of signal reception and emission periods without coordinate grids [@bondi1964]. Penrose derived three-dimensional angular directions from combinatorial $SU(2)$ spin networks [@penrose1971]; Bombelli, Lee, Meyer, and Sorkin modeled spacetime as a locally finite causal poset [@bombelli1987]; Connes and Rovelli developed thermal time and relational quantum mechanics [@connes1994; @rovelli1996]; and hypergraph rewriting models explored discrete causal graph evolution [@gorard2020].
- **Automata decomposition, recurrence, and compressed evolution.** Algebraic decomposition of finite automata into group and flip-flop cascades was established by Krohn and Rhodes [@krohn1965]. Gosper's `HashLife` demonstrated logarithmic acceleration of recurrent cellular structures via canonical macro-step reuse [@gosper1984], while Kac's lemma linked mean recurrence time in discrete ergodic processes to inverse stationary probability [@kac1947].
- **Temporal organization of memory and hippocampal replay.** Cell assemblies were proposed by Hebb [@hebb1949], cross-frequency nesting of neural rhythms was synthesized by Buzsáki [@buzsaki2006], and hippocampal recordings revealed reverse replay of experienced paths [@foster2006], forward preplay and reverse postplay [@diba2007], and constructive trajectories toward novel goal locations [@pfeiffer2013].

**Specific contribution of the present program.** What is introduced here is a **unified, float-free, clock-free discrete architecture of nested return periods** verified at the foundational level in `Lean 4` [@moura2021]:

1. Explicit separation between a period as an executable organization $P$ and its return duration $T(P)$, between full return and phase (partial) return ($G_\phi^k$), and between variable resolution depth and conserved physical berth capacity $C_{\mathrm{total}}(t) = C_{\mathrm{initial}}$.
2. Purely finite derivation of double return ($Q_8$) and non-commutative path states $+0 / -0$ from cyclic three-step order on $V_4$ without postulating $X^2 = -1$ or trigonometry, rigorously separating local node channels from coexisting period rank and from macroscopic echo-time geometry.
3. Formulation of computing memory and a four-stage cybernetic brain (`pm`, `prn-core`) in which memory, imagination, and goal-directed reorganization emerge from bidirectional period coupling without an external controller or scalar reward function.

## 3. Layer I. Primary Definitions and Status of Primitives

### 3.1. Foundational Dependencies and the Deepest Open Problem

Consider the foundational sequence:
$$\begin{gathered}
\text{Elementary Difference } (A \neq B) \longrightarrow \text{Interaction} \longrightarrow \text{Return} \\
\longrightarrow \text{Period } (P) \longrightarrow \text{Nested Period}.
\end{gathered}$$

The logical status of each arrow is fixed explicitly:

- **Difference and pair combinatorics.** Two poles $A$ and $B$ ($A = 1,\; B = 0$) yield four directed pairs: `11` ($A \to A,\; +1:1$), `00` ($B \to B,\; -1:1$), `10` ($A \to B,\; +1:2$), and `01` ($B \to A,\; -1:2$). Iterated pairing produces combinatorial upper bounds $2 \to 4 \to 16 \to 256 \to 2^{2^k}$, which count mathematical combinations rather than physically realized states.
- **Primary interaction rule.** Conservative single-entry relay exchange ($q_{\mathrm{in}} \to [b] \implies [q_{\mathrm{in}}] \to b_{\mathrm{out}}$) and addressed closure of an open half-step `10` by `01` are postulated rules that conserve participant multisets.
- **Origin of encounterability itself (the deepest open problem).** Current discrete models contain no pre-assigned Euclidean space, yet they still specify an initial topology of admissible contacts (berths, ports, or initial links). If time is genuinely primary, the interaction medium itself must also emerge:
  $$\begin{gathered}
  \text{Temporal Difference} \longrightarrow \text{Possibility of Encounter} \longrightarrow \text{Interaction} \\
  \longrightarrow \text{Persistent Coupling} \longrightarrow \text{Space}.
  \end{gathered}$$
  Whether the possibility of encounter can arise purely from coincidence of temporal continuations without a pre-specified adjacency topology stands as the deepest unsolved problem in the physical branch of the theory.
- **Return theorem vs. saturated collective shift primitive.** In any finite closed system of injective transitions, recurrence is strictly proved in `Dynamics.lean`. Conversely, on a fully saturated system with zero vacancies and zero transit latches, `CollectiveTransitionAndHistoryMonoid.lean` proves that single-carrier moves produce zero motion ($\mathrm{movedCount} \le 1 \implies \mathrm{loc}' = \mathrm{loc}$); therefore, leaderless cyclic shifting with individual participant epochs is honestly recorded as an **independent composite-transition primitive**.

### 3.2. Period Organization $P$, Phase Return, and Conserved Capacity

Throughout the apparatus we distinguish: **the period as an organization** $P = [e_0, \dots, e_{n-1}]$ of natural length $n \ge 1$ (unconstrained to powers $2^k$), **its return duration** $T(P)$ ($T(P) = \sum_{i=0}^{n-1} T(e_i)$ on sequential relay trees), **its current phase** $\phi(P)$, and **the period relation** $P_1 : P_2$ capturing coupling structure as well as duration ratio. Equal duration never implies identical organization: $T(P_1) = T(P_2) \not\Rightarrow P_1 = P_2$.

A parent organization $P$ advances only upon actual completion of its live child participation (`child-return`), with no numeric countdown timer. Crucially, **return of a whole relative to one scale does not imply return of all its constituents relative to another**: under a **full return** both the outer boundary and all internal constituents return, whereas under a **phase (partial, observable) return** the outer phase repeats while internal state continues transforming. Two states with identical immediate observation remain distinct whenever they admit distinct future continuations ($s \sim t \iff \forall w,\; O(\mathrm{run}(s, w)) = O(\mathrm{run}(t, w))$, `Memory.lean`).

Birth and cascade dissolution of composite periods reassign ownership of existing berths while strictly conserving total physical capacity (the four-attribute berth pool in `SavedAgreementAndFixedCapacity.lean`): each berth $u \in \{0, \dots, C_{\mathrm{initial}} - 1\}$ separates its immutable `primaryHome`, current `orgOwner`, and `resident` carrier so that $C_{\mathrm{total}}(t) = C_{\mathrm{initial}}$ for all $t$, and abandoned trial forms reclaim without age timers (`Active`, `Latent`, `Reclaimable`).

## 4. Layer II. Machine-Checked Consequences in `Lean 4`

The package `formal/TheoryOfTime/` (`leanprover/lean4:v4.35.0`, `33` modules, `879` theorems audited in `formal/Audit.lean`) is verified in `Lean 4` with zero `Float`, `sorry`, `unsafe`, custom `axiom`, or `native_decide` (establishing exact properties of the discrete model over `Nat`, `Int`, `Bool` without claiming automatic equivalence to bounded `u64` registers or physical nature).

### 4.1. Four Regimes of $(T, X, 4pq)$ and Non-Commutative $+0 / -0$

For signed directed contributions $u, v \in \mathbb{Z}$ (`CollectiveWork.lean`) and non-negative forward/backward step budgets $p, q \in \mathbb{N}$ ($u = +p,\; v = -q$, `RelayGenesisAndCausalTime.lean`), exact integer identities hold:
$$2(u^2 + v^2) = (u + v)^2 + (u - v)^2, \qquad T = p + q, \qquad X = p - q, \qquad T^2 - X^2 = 4pq \ge 0.$$

Ordinary arithmetic zero $0 \in \mathbb{Z}$ retains its standard meaning. Because one-way continuation ($p = 5,\; q = 0$) has non-zero participation despite $4pq = 0$, complete classification requires the pair $(T, X)$:

| Regime ($p, q \in \mathbb{N}$) | $T = p + q$ | $X = p - q$ | $4pq = T^2 - X^2$ | Example $(T, X, 4pq)$ |
| :------------------------ | :------------: | :-----------: | :---------------: | :------------------------------ |
| **1. No participation ($\varnothing$)** | $0$ | $0$ | $0$ | $p=0,\; q=0 \implies (0, 0, 0)$ |
| **2. One-way continuation** | $> 0$ | $\pm T \neq 0$ | $0$ | $p=5,\; q=0 \implies (5, +5, 0)$ |
| **3. Counter-flow with drift** | $> \lvert X \rvert > 0$ | $\neq 0$ | $> 0$ | $p=4,\; q=2 \implies (6, +2, 32)$ |
| **4. Closed counter-flow ($+0 / -0$)** | $> 0$ | $0$ | $T^2 > 0$ | $p=3,\; q=3 \implies (6, 0, 36)$ |

Swapping $p \leftrightarrow q$ leaves $T$ and $4pq$ invariant while flipping the sign of $X$ ($X \mapsto -X$), which vanishes at $p = q$. Hence in Regime 4 ($X = 0,\; 4pq > 0$) scalar invariants cannot distinguish **$+0$** from **$-0$**; that distinction is carried by **non-commutative return-path history** (`ReturnSpaceAndSignedZero.lean`): palindromic backtracking $A B B^{-1} A^{-1} = +1$ yields the home sheet $+0$, whereas traversing a closed square of two non-commuting channels $A B A^{-1} B^{-1} = -1$ produces zero external shift while inverting the internal branch to $-0$ (restored on even traversals).

Across multi-segment counter-histories, $\langle P, Q, S, J\rangle$ forms a non-commutative monoid with product $\langle P_1 + P_2,\; Q_1 + Q_2,\; S_1 + S_2,\; J_1 + J_2 + (P_1 Q_2 - Q_1 P_2)\rangle$ and Lagrange deficit $D = 4(PQ - S^2) = 4\sum_{i<j}(a_i b_j - a_j b_i)^2 \ge 0$ ($D = 0$ iff $p_i : q_i$ stays constant; at length `5`, mirror trees `AABBA` and `ABAAB` share $\langle 3, 2, 0, +2\rangle$, demonstrating that $J$ does not exhaust nested tree structure $P$).

### 4.2. Cyclic Derivation of $Q_8$ and Separation of Four Dimensional Quantities

On $V_4 = \{0, A, B, C\}$ ($C = A \oplus B$), normalized 2-cocycle associativity, pairwise antisymmetry on distinct non-zero elements, and cyclic $\mathbb{Z}_3$ symmetry $A \to B \to C \to A$—**without assuming $X^2 = -1$**—select exactly `2` tables out of `512`, both forcing $\omega(A,A)=\omega(B,B)=\omega(C,C)=1$ ($Q_8$), while any $\mathbb{F}_2$-bilinear form with universal double return obeys $\dim_{\mathbb{F}_2} E \le 2$ (`CyclicPhaseAndRingPacket.lean`). For the shift-invariant ring law $\omega_N$, length $N = 3$ is unique among all $N \ge 2$; the minimal transferable $Q_8$ packet with positive volume ($\operatorname{CM}_4 = 32abc = 96$) occupies `5` active positions in a `6`-step window for $N \ge 7$, and two approaching packets compress their joint Gram determinant across steps $144 \to 128 \to 96 \to 80 \to 48 \to 0$, locking at $d = 1$ into a fully commuting rank-`5` pair.

Four distinct quantities must never be conflated:

| Quantity | Formal Object | True Meaning |
| :--------------------------- | :------------------------- | :---------------------------------------------- |
| **1. Node generators** | $k \le 2$ ($\dim_{\mathbb{F}_2} E \le 2$) | Algebraic generating basis of one local $Q_8$ node |
| **2. Local node channels** | $2^k - 1 = 3$ ($\pm i, \pm j, \pm k$) | Non-central anticommuting directions of one node up to sign |
| **3. Network spatial dimension** | Echo-ball growth $M(r) \sim r^D$ | Macroscopic geometry of the coupled period network |
| **4. Coexisting period count** | Rank $m$ ($\le 2^m$ bit states) | Organizational complexity, matter density, and memory capacity |

Having `3` channels in a single $Q_8$ node does not by itself imply three-dimensionality of the global network ($F_3 \sim 5^r$, Heisenberg group $\sim r^4$, commuting $\mathbb{Z}^3$ lattice $S(r) = 4r^2 + 2,\; \Delta^3 M = 8$), whereas high rank $m$ of coexisting periods is required for state richness (global rank $D = 3$ caps bit-tapes at $2^3 = 8$ states).

## 5. Layer III. Computational Execution Methods

1. **Unambiguous phase-return folding $G_\phi^k$.** Starting at phase $\phi \in \{0, \dots, W - 1\}$ with internal state $u \in \mathcal{U}$ and $n \ge 0$ agreed contour-advancement steps:
   $$n = k W + r, \qquad k = \left\lfloor \frac{n}{W} \right\rfloor, \qquad 0 \le r < W, \qquad u' = R_{\phi, r}\bigl(G_\phi^k(u)\bigr),$$
   where $G_\phi$ is one full phase turn of length $W$ starting at $\phi$ and $R_{\phi, r}$ advances the remaining $r$ steps. Under full return, $G_\phi(u) = u$ along the cycle (not necessarily across all $\mathcal{U}$); under phase return, $G_\phi(u) \neq u$. Genuine computational speedup holds precisely when $G_\phi$ admits compact composition without state-description blowup in $k$ (finite-order operators, finite port permutations in $O(\log k)$, or doubling towers $T_d = 2^d$ in $2d$ references evaluated by `fastTowerStand` in $d$ steps).
2. **Spinor teleportation and residence-time probability.** The remainder $r_n = (n \cdot p) \bmod (2q)$ yields fractional phase and sheet with exact period $T_{2q} = 2q / \gcd(p, 2q)$ ($2q$ with true sheet inversion at $n = q$ when $\gcd(p, q) = 1$ and $p$ is odd; $q$ with no sheet flip when $p$ is even). Under uniform phase, an event occupying $m$ phases of $T(P)$ has exact residence fraction $m / T(P)$ ($1 / T(P)$ for one phase) without `Softmax` or random number generators.
3. **Clock-free meeting arithmetic and partial-return divisors.** Two coupled contours meet iff $r_1 \equiv r_2 \pmod{\gcd(W_1, W_2)}$, with first encounter found directly by CRT ($n \equiv 30 \pmod{31},\; n \equiv 36 \pmod{37} \implies n = 1146$). Conversely, partial return in $N = pq$ ($x \equiv y \pmod p,\; x \not\equiv y \pmod q$) exposes a nontrivial proper divisor $1 < \gcd(|x - y|, N) < N$ (proved in `SavedAgreementAndFixedCapacity.lean`; the divisor lies in $\{p, q\}$ for distinct primes $p, q$, whereas e.g. $p = 3,\; q = 4,\; x = 7,\; y = 1 \implies \gcd(6, 12) = 6$).
4. **Variable resolution depth.** An intact composite contour whose essential couplings remain unchanged (`EssentialRelationsIntact`) steps as a single unit, while perturbations on `touched` berths affect at most $|\mathrm{touched}|$ disjoint contours. Whether saved coordination achieves net causal-work savings under fixed capacity $C_{\mathrm{total}}(t) = C_{\mathrm{initial}}$ is the empirical target of `GENESIS III.5` in `pm`. *(Separately, archived `Qwen2.5-0.5B` receipts record a bit-exact `31.5%` storage reduction from `988.10 MB` to `677.15 MB` over `4,784` scalar value forms with deterministic `f64`-reference fidelity, explicitly distinguishing slow cold-path execution from fast recalled-context retrieval.)*

## 6. Layer IV. Ten Open Hypotheses, Physical Protocol, and Cybernetic Brain

| # | Hypothesis | Core Open Verification Target |
| ---: | :------------------------- | :---------------------------------------------------------- |
| 1 | **Primacy of Time** | Emergence of encounterability itself from temporal continuations without pre-given adjacency |
| 2 | **Nature of Dimensionality** | Self-assembly of an extended commuting echo fabric $M(r) \sim r^3$ ($\Delta^3 M = 8$) from local $Q_8$ nodes |
| 3 | **Nature of Matter** | Matter as persistent coupling of coexisting periods; particle as an indivisible transferable return node |
| 4 | **Mass, Momentum, and Charge** | $4pq > 0$ at $X = 0$ as rest mass, $X \neq 0$ as momentum, and an organizational invariant for electric charge |
| 5 | **Nature of Inertia** | Preservation of $P_1 : P_2$ without recoordination ($D = 0$) and deficit $D = 4(PQ - S^2) > 0$ at turns |
| 6 | **Nature of Memory** | Net causal-work reduction under conserved berth capacity $C_{\mathrm{total}}(t) = C_{\mathrm{initial}}$ (`GENESIS III.5`) |
| 7 | **Nature of Intelligence** | Reorganization of continuing past by possible future ($\mathcal{M}_1 \to \mathcal{M}_2$) without an external dispatcher |
| 8 | **Nature of Consciousness** | Organizational criterion distinguishing unified multi-period subjectivity from clock synchronization |
| 9 | **Inverse Arithmetic** | Coupled-period dynamics drawing phases toward partial-return points faster than classical search |
| 10 | **Recursive Universality** | Invariance of the closure and return law across elementary nodes, memory, and goal-directed thought |

**Separating momentum from charge and the `Frozen Material Protocol`.** Because a resting electron carries electric charge at zero momentum whereas a photon carries momentum ($T > 0,\; \lvert X\rvert = T,\; 4pq = 0$) with zero charge, $X = p - q$ represents kinematic external transport (momentum), while electric charge must be governed by a motion-invariant property of internal node orientation or return-path topology. Against smooth continuum baselines, three falsifiable predictions are fixed: (1) discrete step modulation of double-impact response in $\Delta t \bmod T(P)$, (2) quantized ejection of non-commensurate residue upon `1:1` phase capture, and (3) zero energy transfer outside $\gcd(W_1, W_2)$ windows with helicity inversion across a `[0]` coherence throat.

**Four stages of the cybernetic brain (`GENESIS IV` and `prn-core`).** A senior period $P$ holds no privileged dispatcher authority and carries no scalar reward; practical advantage over static-vector neural networks must be measured across four sequential stages: **(1) Memory** (reproduce experienced organization) $\to$ **(2) Imagination** (compose unexperienced $\mathsf{A} \to \mathsf{B} \to \mathsf{C} \to \mathsf{D}$ from $\mathsf{A} \to \mathsf{B}$, $\mathsf{B} \to \mathsf{C}$, $\mathsf{C} \to \mathsf{D}$) $\to$ **(3) Intelligence** (reorganize identical past memory into distinct $\mathcal{M}_1, \mathcal{M}_2$ under distinct possible futures $P_1, P_2$, avoiding trivial dark-room shutdown) $\to$ **(4) Autonomous Goal-Directedness** (generate causal goals from unclosed internal relations without infinite looping on unsolvable contradictions).

## 7. Reproducibility and Subsequent Trilogy Papers

The formal `TheoryOfTime` kernel (`33` `Lean 4` modules, `879` theorems) and exact integer checks run offline via:

```sh
cd formal
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
cd ..
python3 verify_phase_dimension.py
python3 verify.py
```

This preprint (Paper I) will be followed by **Paper II** (*Computing Memory from Return Periods: Self-Organization, Local Coordination, and Inertial Continuation*, upon completion of `GENESIS III.5` in `pm`) and **Paper III** (*The Cybernetic Brain: The Formation of the Present through Past and Future*, developing `GENESIS IV` and `prn-core`).

## References
