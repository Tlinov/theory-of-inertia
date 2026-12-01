import Distinguishability.Foundations
import Distinguishability.ConstantEnclosures
import Std

namespace Distinguishability

/-- Scalar physical inputs of the table. Mixing angles and CP phases are in turns.
    The probe period and the number of active flavours are arguments of row 13. -/
inductive RatioRoot where
  | alpha | planck | cosmic | weak | qcd
  | proton | neutron | muon | tau | up | down | strange | charm | bottom | top
  | nu1 | nu2 | nu3 | higgs | wBoson | zBoson | carbon
  | ck12 | ck13 | ck23 | pm12 | pm13 | pm23 | ckPhase | pmPhase | strongPhase
  | electronG | protonG | neutronG | muonG
  deriving DecidableEq, BEq, Repr

inductive ConstantAtom where
  | integer (z : Int) | root (r : RatioRoot) | kappa | wienPeak | probePeriod | flavours
  deriving DecidableEq, Repr

inductive ConstantUnary where
  | sqrt | log | acosTurns
  deriving DecidableEq, Repr

inductive ConstantBinary where
  | times | over | minus
  deriving DecidableEq, Repr

inductive ConstantExpr where
  | atom (a : ConstantAtom)
  | ref (position member : Nat)
  | unary (op : ConstantUnary) (x : ConstantExpr)
  | binary (op : ConstantBinary) (x y : ConstantExpr)
  deriving Repr

private def lit (n : Int) := ConstantExpr.atom (.integer n)
private def parameter (r : RatioRoot) := ConstantExpr.atom (.root r)
private def row (n : Nat) := ConstantExpr.ref n 0
private def times := ConstantExpr.binary .times
private def over := ConstantExpr.binary .over
private def minus := ConstantExpr.binary .minus
private def square (x : ConstantExpr) := times x x
private def inverse (x : ConstantExpr) := over (lit 1) x
private def rootMass (r : RatioRoot) := inverse (parameter r)
private def kap := ConstantExpr.atom .kappa
private def radical := ConstantExpr.unary .sqrt
private def weakAngle := ConstantExpr.unary .acosTurns (over (row 31) (row 32))
private def strongRunning := over kap (times
  (minus (lit 11) (over (times (lit 2) (.atom .flavours)) (lit 3)))
  (.unary .log (over (parameter .qcd) (.atom .probePeriod))))

/-- Row numbers are one-based as in Table VI. Family members are zero-based.
    Quark masses carry their stated scale convention. The positive Wien peak is
    the nonzero root of x = 5(1-exp(-x)). Angle coordinates specify the branch. -/
def constantsTable : List (String × List ConstantExpr) := [
  ("c", [lit 1]), ("G", [times kap (square (row 41))]), ("h", [lit 1]),
  ("hbar", [over (row 3) kap]), ("e", [lit 1]), ("alpha", [parameter .alpha]),
  ("k_B", [lit 1]), ("Lambda", [over (lit 3) (square (parameter .cosmic))]),
  ("epsilon_0", [inverse (times (row 10) (square (row 1)))]),
  ("mu_0", [times (lit 2) (row 6)]), ("k_e", [inverse (times (times (lit 2) kap) (row 9))]),
  ("G_F", [over (square (parameter .weak)) (radical (lit 2))]),
  ("alpha_s(Q)", [strongRunning]), ("g_W", [over (times (lit 2) (row 31)) (row 33)]),
  ("g_Y", [over (times (lit 2) (radical (minus (square (row 32)) (square (row 31))))) (row 33)]),
  ("theta_W/turn", [weakAngle]), ("Lambda_QCD", [inverse (parameter .qcd)]),
  ("m_e", [lit 1]), ("m_p", [rootMass .proton]), ("m_n", [rootMass .neutron]),
  ("m_mu", [rootMass .muon]), ("m_tau", [rootMass .tau]), ("m_u", [rootMass .up]),
  ("m_d", [rootMass .down]), ("m_s", [rootMass .strange]), ("m_c", [rootMass .charm]),
  ("m_b", [rootMass .bottom]), ("m_t", [rootMass .top]),
  ("m_nu", [rootMass .nu1, rootMass .nu2, rootMass .nu3]), ("m_H", [rootMass .higgs]),
  ("m_W", [rootMass .wBoson]), ("m_Z", [rootMass .zBoson]), ("v_H", [rootMass .weak]),
  ("lambda_H", [over (square (row 30)) (times (lit 2) (square (row 33)))]),
  ("y_f", ([row 18, row 21, row 22, row 23, row 24, row 25, row 26, row 27, row 28,
    .ref 29 0, .ref 29 1, .ref 29 2].map fun mass => over (times (radical (lit 2)) mass) (row 33))),
  ("CKM/turn", [parameter .ck12, parameter .ck13, parameter .ck23]),
  ("PMNS/turn", [parameter .pm12, parameter .pm13, parameter .pm23]),
  ("delta_CKM/turn", [parameter .ckPhase]), ("delta_PMNS/turn", [parameter .pmPhase]),
  ("theta_QCD/turn", [parameter .strongPhase]),
  ("t_P", [parameter .planck]), ("l_P", [times (row 1) (row 41)]),
  ("m_P", [over (row 4) (times (row 41) (square (row 1)))]),
  ("E_P", [times (row 43) (square (row 1))]), ("T_P", [over (row 44) (row 7)]),
  ("f_P", [inverse (row 41)]), ("q_P", [over (row 5) (radical (row 6))]),
  ("rho_P", [over (row 43) (row 54)]), ("F_P", [over (row 44) (row 42)]),
  ("P_P", [over (row 44) (row 41)]), ("p_P", [times (row 43) (row 1)]),
  ("pressure_P", [over (row 49) (row 55)]), ("a_P", [over (row 1) (row 41)]),
  ("V_P", [times (row 42) (square (row 42))]), ("A_P", [square (row 42)]),
  ("R_infty", [over (row 63) (times (lit 2) (times (row 3) (row 1)))]),
  ("a_0", [over (row 4) (times (row 18) (times (row 1) (row 6)))]),
  ("mu_B", [over (times (row 5) (row 4)) (times (lit 2) (row 18))]),
  ("mu_N", [over (times (row 5) (row 4)) (times (lit 2) (row 19))]),
  ("lambda_C", [times (row 1) (row 61)]), ("T_C", [over (row 3) (times (row 18) (square (row 1)))]),
  ("r_e", [times (square (row 6)) (row 57)]),
  ("E_h", [times (times (row 18) (square (row 1))) (square (row 6))]),
  ("Phi_0", [over (row 3) (times (lit 2) (row 5))]),
  ("G_0", [over (times (lit 2) (square (row 5))) (row 3)]),
  ("Z_0", [times (row 10) (row 1)]), ("K_J", [over (times (lit 2) (row 5)) (row 3)]),
  ("R_K", [over (row 3) (square (row 5))]), ("N_A/participant", [lit 1]),
  ("F", [times (row 69) (row 5)]), ("R", [times (row 69) (row 7)]),
  ("sigma_SB", [over (times kap (square (square kap))) (lit 240)]),
  ("b_Wien", [over (row 75) (.atom .wienPeak)]), ("c_1", [times kap (times (row 3) (square (row 1)))]),
  ("c_2", [over (times (row 3) (row 1)) (row 7)]), ("m_u_atomic", [over (lit 1) (times (lit 12) (parameter .carbon))]),
  ("sigma_T", [over (times (times (lit 4) kap) (square (row 62))) (lit 3)]),
  ("g_e", [times (lit (-1)) (parameter .electronG)]), ("g_p", [parameter .protonG]),
  ("g_n", [times (lit (-1)) (parameter .neutronG)]), ("g_mu", [times (lit (-1)) (parameter .muonG)])]

structure ConstantRead (A : Type) where
  atom : ConstantAtom → Option A
  unary : ConstantUnary → A → Option A
  binary : ConstantBinary → A → A → Option A

def foldConstant (read : ConstantRead A) (lookup : Nat → Nat → Option A) : ConstantExpr → Option A
  | .atom a => read.atom a
  | .ref n m => lookup n m
  | .unary op x => do read.unary op (← foldConstant read lookup x)
  | .binary op x y => do read.binary op (← foldConstant read lookup x) (← foldConstant read lookup y)

def tableValue (read : ConstantRead A) : Nat → Nat → Nat → Option A
  | 0, _, _ => none
  | fuel+1, n+1, m => do
    let entry ← constantsTable[n]?
    let expr ← entry.2[m]?
    foldConstant read (tableValue read fuel) expr
  | _+1, 0, _ => none

/-- Read the same graph as outward rational intervals. Analytic rows preserve
    the scale, the positive branch and the domain of the named function. -/
def intervalRead (depth : Nat) (physical : RatioRoot → RatioBounds)
    (probe : RatioBounds) (active : Nat) : ConstantRead RatioBounds where
  atom
    | .integer z => some (z,z)
    | .root r => some (physical r)
    | .kappa => some (fullTurnBounds depth)
    | .wienPeak => some (wienPeakBounds depth)
    | .probePeriod => some probe
    | .flavours => some (active,active)
  unary
    | .sqrt, x => positiveSqrtBounds depth x
    | .acosTurns, x => weakTurnBounds depth x
    | .log, x => if x.1 ≤ 0 then none else
        some ((positiveLogBounds depth x.1).1, (positiveLogBounds depth x.2).2)
  binary
    | .times, x,y => some (boundsProduct x y)
    | .over, x,y => boundsQuotient x y
    | .minus, x,y => some (x.1-y.2,x.2-y.1)

def rootSupport : ConstantRead (List RatioRoot) where
  atom a := some (match a with | .root r => [r] | _ => [])
  unary _ xs := some xs
  binary _ xs ys := some (xs++ys).eraseDups

def tableComplete : Bool := constantsTable.zipIdx.all fun ((_, es), i) =>
  !es.isEmpty && es.zipIdx.all fun (_,j) => (tableValue rootSupport 8 (i+1) j).isSome

theorem constants_graph_complete : constantsTable.length = 81 ∧
    (constantsTable.map Prod.fst).Nodup ∧ tableComplete = true := by decide +kernel

def graphPhysicalInputs : List RatioRoot := (constantsTable.zipIdx.flatMap fun ((_,es),i) =>
  es.zipIdx.flatMap fun (_,j) => (tableValue rootSupport 8 (i+1) j).getD []).eraseDups

theorem graph_physical_input_count : graphPhysicalInputs.length = 35 := by decide +kernel

/-- Exact Laurent monomials. Doubled exponents include the half power in q_P.
    Other roots and analytic operations are deliberately outside this subalgebra. -/
structure ScaleMonomial where
  coefficient : Rat
  angle : Int
  coupling : Int
  planck : Int
  deriving DecidableEq, Repr

def scaleReduction : ConstantRead ScaleMonomial where
  atom
    | .integer z => some ⟨z,0,0,0⟩
    | .kappa => some ⟨1,2,0,0⟩
    | .root .alpha => some ⟨1,0,2,0⟩
    | .root .planck => some ⟨1,0,0,2⟩
    | _ => none
  unary
    | .sqrt, ⟨1,k,a,p⟩ => if k%2=0 ∧ a%2=0 ∧ p%2=0 then some ⟨1,k/2,a/2,p/2⟩ else none
    | _, _ => none
  binary
    | .times, x, y => some ⟨x.coefficient*y.coefficient,x.angle+y.angle,x.coupling+y.coupling,x.planck+y.planck⟩
    | .over, x, y => if y.coefficient = 0 then none else
        some ⟨x.coefficient/y.coefficient,x.angle-y.angle,x.coupling-y.coupling,x.planck-y.planck⟩
    | .minus, x, y => if (x.angle,x.coupling,x.planck) = (y.angle,y.coupling,y.planck)
        then some ⟨x.coefficient-y.coefficient,x.angle,x.coupling,x.planck⟩ else none

def scaleRows (v : ScaleMonomial) : List Nat :=
  ((List.range constantsTable.length).map (·+1)).filter fun i => tableValue scaleReduction 8 i 0 == some v

theorem unit_and_geometric_rows :
    scaleRows ⟨1,0,0,0⟩ = [1,3,5,7,18,60,61,68,69,70,71,75] ∧
    scaleRows ⟨1/2,0,0,0⟩ = [64] ∧ scaleRows ⟨2,0,0,0⟩ = [65,67] ∧
    scaleRows ⟨1,2,0,0⟩ = [74] ∧ scaleRows ⟨1/240,10,0,0⟩ = [72] := by decide +kernel

theorem atomic_ladder_reduction :
    [9,10,11,56,57,62,63,66,77].map (fun i => tableValue scaleReduction 8 i 0) =
    ([⟨1/2,0,-2,0⟩,⟨2,0,2,0⟩,⟨1,-2,2,0⟩,⟨1/2,0,4,0⟩,⟨1,-2,-2,0⟩,
      ⟨1,-2,2,0⟩,⟨1,0,4,0⟩,⟨2,0,2,0⟩,⟨4/3,-2,4,0⟩] : List ScaleMonomial).map some := by decide +kernel

theorem planck_ladder_reduction :
    (List.range 15).map (fun j => tableValue scaleReduction 8 (41+j) 0) =
    ([⟨1,0,0,2⟩,⟨1,0,0,2⟩,⟨1,-2,0,-2⟩,⟨1,-2,0,-2⟩,⟨1,-2,0,-2⟩,⟨1,0,0,-2⟩,
      ⟨1,0,-1,0⟩,⟨1,-2,0,-8⟩,⟨1,-2,0,-4⟩,⟨1,-2,0,-4⟩,⟨1,-2,0,-2⟩,
      ⟨1,-2,0,-8⟩,⟨1,0,0,-2⟩,⟨1,0,0,6⟩,⟨1,0,0,4⟩] : List ScaleMonomial).map some := by decide +kernel

/-- Exact rational fragment used to separate independent physical inputs.
    A singular denominator and a quantity outside this fragment have no rational readout. -/
def rationalRead (v : RatioRoot → Rat) : ConstantRead Rat where
  atom
    | .integer n => some n
    | .root r => some (v r)
    | _ => none
  unary _ _ := none
  binary
    | .times, x,y => some (x*y)
    | .over, x,y => if y=0 then none else some (x/y)
    | .minus, x,y => some (x-y)

def independentRow : RatioRoot → Nat × Nat
  | .alpha => (6,0) | .planck => (41,0) | .cosmic => (8,0) | .weak => (33,0) | .qcd => (17,0)
  | .proton => (19,0) | .neutron => (20,0) | .muon => (21,0) | .tau => (22,0)
  | .up => (23,0) | .down => (24,0) | .strange => (25,0) | .charm => (26,0)
  | .bottom => (27,0) | .top => (28,0) | .nu1 => (29,0) | .nu2 => (29,1) | .nu3 => (29,2)
  | .higgs => (30,0) | .wBoson => (31,0) | .zBoson => (32,0) | .carbon => (76,0)
  | .ck12 => (36,0) | .ck13 => (36,1) | .ck23 => (36,2)
  | .pm12 => (37,0) | .pm13 => (37,1) | .pm23 => (37,2)
  | .ckPhase => (38,0) | .pmPhase => (39,0) | .strongPhase => (40,0)
  | .electronG => (78,0) | .protonG => (79,0) | .neutronG => (80,0) | .muonG => (81,0)

private def sampleScales : RatioRoot → Rat
  | .wBoson => 2
  | .zBoson => 1
  | _ => 1/16

theorem all_constants_have_executable_witness :
    (constantsTable.zipIdx.all fun ((_, es),i) => es.zipIdx.all fun (_,j) =>
      match tableValue (intervalRead 4 (fun r => (sampleScales r,sampleScales r))
        (1/32,1/32) 3) 8 (i+1) j with
      | some (l,h) => decide (l ≤ h)
      | none => false) = true := by decide +kernel

theorem every_free_input_is_observable (r : RatioRoot) :
    let (i,j) := independentRow r
    let changed := fun t => if t=r then 9/8*sampleScales t else sampleScales t
    (tableValue rootSupport 8 i j = some [r]) ∧
    tableValue (rationalRead sampleScales) 8 i j ≠ tableValue (rationalRead changed) 8 i j := by
  cases r <;> decide +kernel

/-- Conditional Schwinger comparison. `p` is half a full turn and `a` is
    the positive inverse coupling. The electromagnetic term is an input law. -/
theorem schwinger_first_partial_quotients (p a : Rat)
    (pLo : 314159/100000 ≤ p) (pHi : p ≤ 314160/100000)
    (aLo : 137035999156/1000000000 ≤ a) (aHi : a ≤ 137035999198/1000000000) :
    cfDigits 2 (2+1/(p*a)) = [2,430] := by
  let l : Rat := 314159/100000*(137035999156/1000000000)
  let h : Rat := 314160/100000*(137035999198/1000000000)
  have hl : l ≤ p*a := by
    have x := Rat.mul_le_mul_of_nonneg_right pLo (show 0 ≤ a by grind)
    have y := Rat.mul_le_mul_of_nonneg_left aLo (show (0:Rat) ≤ 314159/100000 by decide +kernel)
    dsimp [l]; grind
  have hh : p*a ≤ h := by
    have x := Rat.mul_le_mul_of_nonneg_right pHi (show 0 ≤ a by grind)
    have y := Rat.mul_le_mul_of_nonneg_left aHi (show (0:Rat) ≤ 314160/100000 by decide +kernel)
    dsimp [h]; grind
  have lp : 0 < l := by decide +kernel
  have x := positive_reciprocal_order l (p*a) lp hl
  have y := positive_reciprocal_order (p*a) h (by grind) hh
  exact certified_cf_on_whole_interval [2,430] (2+1/h) _ (2+1/l)
    (by grind) (by grind) (by decide +kernel)

end Distinguishability
