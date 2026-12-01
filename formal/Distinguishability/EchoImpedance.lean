import Distinguishability.MeasuredRatios

namespace Distinguishability

/-- B inward ports, F outward ports. An outward visit returns with fraction h.
    R counts eventual returns to the preceding shell before escape. -/
theorem conservative_shell_elimination (B F h R : Rat)
    (balance : (B+F)*R = B+F*h*R) (live : B+F*(1-h) ≠ 0) :
    R = B/(B+F*(1-h)) := by
  have one := Rat.div_mul_cancel (a := B) live
  have eq : R*(B+F*(1-h)) = B := by grind
  grind

/-- E_0/E_r in the outward cover by reduced words of three commuting channels. -/
def mixedShellZ : Nat → Rat
  | 0 => 1
  | r+1 => mixedShellZ r + 1/(2*((r:Rat)+1)*(r+2)+1)

/-- In units of the central cut, the number of open outward contacts. -/
def shellCut (r : Nat) : Rat := 2*(r:Rat)*(r+1)+1

theorem shell_cut_positive (r : Nat) : 0 < shellCut r := by
  unfold shellCut
  have hr : (0:Rat) ≤ r := by exact_mod_cast Nat.zero_le r
  have := Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel : (0:Rat) ≤ 2) hr)
    (show (0:Rat) ≤ r+1 by grind)
  grind

/-- The reciprocal escape fraction solves a linear recurrence on cuts after
    eliminating the repeated returns at each open contact. -/
theorem reciprocal_escape_transfer (B F h R Z W : Rat)
    (balance : (B+F)*R=B+F*h*R) (escape : Z*(1-R)=1)
    (outer : W*(1-h)=1) (flux : F ≠ 0) : Z = 1+B/F*W := by
  have hdiv := Rat.div_mul_cancel (a := B) flux
  grind

def mixedPortZ (r : Nat) : Nat → Rat
  | 0 => 1
  | n+1 => 1 + shellCut r / shellCut (r+1) * mixedPortZ (r+1) n

theorem mixed_port_depth_increment (r n : Nat) :
    mixedPortZ r (n+1) - mixedPortZ r n = shellCut r / shellCut (r+n+1) := by
  induction n generalizing r with
  | zero => simp [mixedPortZ]; grind
  | succ n ih =>
    have h := ih (r+1)
    clear ih
    rw [show r+(n+1)+1 = (r+1)+n+1 by omega]
    change (1 + shellCut r / shellCut (r+1) * mixedPortZ (r+1) (n+1)) -
      (1 + shellCut r / shellCut (r+1) * mixedPortZ (r+1) n) = _
    have factor (k x y : Rat) : (1+k*x)-(1+k*y) = k*(x-y) := by grind
    rw [factor, h, Rat.div_def (shellCut (r+1)), ← Rat.mul_assoc,
      Rat.div_mul_cancel (Rat.ne_of_gt (shell_cut_positive (r+1)))]
    rfl

theorem shell_operator_produces_impedance (n : Nat) : mixedPortZ 0 n = mixedShellZ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := mixed_port_depth_increment 0 n
    rw [ih, Nat.zero_add] at h
    have c0 : shellCut 0 = 1 := by decide +kernel
    rw [c0] at h
    simp only [mixedShellZ]
    unfold shellCut at h
    push_cast at h
    grind

theorem port_classes_give_cut (r : Nat) :
    6+12*(r:Int)+4*r*(r-1) = 4*(r+1)^2+2 ∧
    5*6 + 4*(12*(r:Int)) + 3*(4*r*(r-1)) = 6*(2*(r+1)*(r+2)+1) := by
  constructor <;> grind

theorem reciprocal_tail_step (u : Rat) (hu : 0 < u) :
    1/(2*u*(u+1)) = 1/(2*u)-1/(2*(u+1)) := by
  have hv : 0 < u+1 := by grind
  have h2 := Rat.mul_pos (by decide +kernel : (0:Rat)<2) hu
  have h3 := Rat.mul_pos (by decide +kernel : (0:Rat)<2) hv
  have h4 := Rat.mul_pos h2 hv
  have a := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt h2)
  have b := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt h3)
  have c := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt h4)
  grind

theorem mixed_shell_impedance_upper (r : Nat) :
    mixedShellZ r ≤ 3/2-1/(2*((r:Rat)+1)) := by
  induction r with
  | zero => decide +kernel
  | succ r ih =>
    let u : Rat := (r:Rat)+1
    have hu : 0 < u := by dsimp [u]; grind
    have hv : 0 < u+1 := by grind
    have hd := Rat.mul_pos (Rat.mul_pos (by decide +kernel : (0:Rat)<2) hu) hv
    have step := positive_reciprocal_order (2*u*(u+1)) (2*u*(u+1)+1) hd (by grind)
    rw [reciprocal_tail_step u hu] at step
    unfold u at step
    simp only [mixedShellZ]
    push_cast
    grind

theorem shell_cannot_reach_reference (r : Nat) : mixedShellZ r < 2 := by
  have h := mixed_shell_impedance_upper r
  have hp : (0:Rat) < 2*((r:Rat)+1) := by grind
  have hpos := Rat.inv_pos.mpr hp
  simp only [Rat.div_def, Rat.one_mul] at h
  grind

/-- In a recurrent two-shell trace, the inner rotor serves 1 inward and 5
    outward contacts and the outer rotor serves 5 inward and 13 outward.
    Before the inner boundary an arbitrary source may keep a unit for any
    number of offers. Only actual launches appear in these balances. -/
theorem gated_two_shell_flux (launched escaped inner outer : Nat)
    (first : launched+5*outer = 6*inner) (second : 5*inner = 18*outer)
    (exitCount : escaped=13*outer) : 65*launched = 83*escaped := by omega

theorem source_wait_factorization (offers launched escaped : Rat)
    (enters : 0 < launched) (leaves : 0 < escaped) :
    offers/escaped = offers/launched * (launched/escaped) := by
  have h := Rat.div_mul_cancel (a := offers) (Rat.ne_of_gt enters)
  have e := Rat.div_mul_cancel (a := launched) (Rat.ne_of_gt leaves)
  have t := Rat.div_mul_cancel (a := offers) (Rat.ne_of_gt leaves)
  grind

end Distinguishability
