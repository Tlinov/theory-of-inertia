import Distinguishability.EnergyClosure
import Distinguishability.ReturnGeometry

namespace Distinguishability

/- A handover relocates a tagged continuation; it does not duplicate it. -/
theorem weave_handover_conserves (x : α) (pending assigned : List α) :
    (pending ++ x :: assigned).Perm ((x :: pending) ++ assigned) := by
  exact List.perm_middle

theorem complete_owner_rows (rows : List (List α)) (width : Nat)
    (closed : ∀ row ∈ rows, row.length=width) :
    rows.flatten.length=width*rows.length := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
    have head := closed row (by simp)
    have tail : ∀ r ∈ rest, r.length=width := by
      intro r hr
      exact closed r (by simp [hr])
    simp [List.flatten_cons,head,ih tail,Nat.mul_add,Nat.add_comm]

/- The product is a conclusion of tagged conservation and complete owner
   returns. Completeness of this particular organization remains a premise. -/
theorem closed_weave_preserves_rectangle (oldRows newRows : List (List α))
    (oldWidth newWidth : Nat)
    (oldClosed : ∀ row ∈ oldRows, row.length=oldWidth)
    (newClosed : ∀ row ∈ newRows, row.length=newWidth)
    (retained : oldRows.flatten.Perm newRows.flatten) :
    oldWidth*oldRows.length=newWidth*newRows.length := by
  rw [← complete_owner_rows oldRows oldWidth oldClosed,
      ← complete_owner_rows newRows newWidth newClosed]
  exact retained.length_eq

/- A permitted A/B relay can change the body's product. Only the combined
   body plus incoming/outgoing participants is required to be conserved. -/
theorem binary_relay_changes_body_rectangle :
    (2:Nat)*2 ≠ 3*1 ∧ 2+2+1=3+1+1 := by decide

theorem binary_relay_rest_invariant_changes :
    (4:Int)*(4)-0*0 ≠ 4*4-2*2 := by decide

theorem binary_relay_actual_exchange :
    (Action.exchange (2 : Fin 5) 4).apply #v[true,true,false,false,true] =
      #v[true,true,true,false,false] := by decide

/- Pair-sum induction gives E^2-|P|^2/2 from endpoint incidence alone.
   Every port has two distinct endpoints and squared count 2. -/
theorem spatial_incidence_induction (w p0 p1 p2 p3 r0 r1 r2 r3 : Int)
    (unitPort : r0*r0+r1*r1+r2*r2+r3*r3=2) :
    2*(w+1)*(w+1)-((p0+r0)*(p0+r0)+(p1+r1)*(p1+r1)+
      (p2+r2)*(p2+r2)+(p3+r3)*(p3+r3)) =
    2*w*w-(p0*p0+p1*p1+p2*p2+p3*p3)+
      2*(2*w-(p0*r0+p1*r1+p2*r2+p3*r3)) := by grind

theorem spatial_elastic_work (w z p0 p1 p2 p3 q0 q1 q2 q3 : Int)
    (retained : 2*w*w-(p0*p0+p1*p1+p2*p2+p3*p3)=
      2*z*z-(q0*q0+q1*q1+q2*q2+q3*q3)) :
    2*(z-w)*(z+w)=(q0-p0)*(q0+p0)+(q1-p1)*(q1+p1)+
      (q2-p2)*(q2+p2)+(q3-p3)*(q3+p3) := by grind

def portInventory (give receive : Fin 4) : ContactFour :=
  ⟨(if receive=0 then 1 else 0)-(if give=0 then 1 else 0),
   (if receive=1 then 1 else 0)-(if give=1 then 1 else 0),
   (if receive=2 then 1 else 0)-(if give=2 then 1 else 0),
   (if receive=3 then 1 else 0)-(if give=3 then 1 else 0)⟩

theorem port_inventory_unit : ∀ give receive : Fin 4, give≠receive →
    contactDot (portInventory give receive) (portInventory give receive)=2 := by decide

theorem unshared_port_returns_nonnegative : ∀ a b c d : Fin 4,
    a≠b → c≠d → 0 ≤ 2-contactDot (portInventory a b) (portInventory c d) ∧
      2-contactDot (portInventory a b) (portInventory c d) ≤ 4 := by decide

def spatialWordInventory : List ContactFour → ContactFour
  | [] => ⟨0,0,0,0⟩
  | x::xs => contactAdd x (spatialWordInventory xs)

def spatialWordReturns : List ContactFour → Int
  | [] => 0
  | x::xs => 2*(xs.length:Int)-contactDot x (spatialWordInventory xs)+spatialWordReturns xs

theorem spatial_word_rest_identity (word : List ContactFour)
    (unit : ∀ p ∈ word, contactDot p p=2) :
    2*(word.length:Int)*(word.length:Int)-
      contactDot (spatialWordInventory word) (spatialWordInventory word)=
      2*spatialWordReturns word := by
  induction word with
  | nil => simp [spatialWordInventory,spatialWordReturns,contactDot]
  | cons p rest ih =>
    have head := unit p (by simp)
    have tail : ∀ q ∈ rest, contactDot q q=2 := by
      intro q hq
      exact unit q (by simp [hq])
    have previous := ih tail
    simp only [List.length_cons,Int.natCast_add,Int.natCast_one,
      spatialWordInventory,spatialWordReturns]
    simp only [contactDot,contactAdd] at head previous ⊢
    grind

/- Exact 3D executor controls at M=12: P=5 and P=9 give integer energies. -/
theorem spatial_recoil_five : (12:Int)^2+5^2=13^2 := by decide
theorem spatial_recoil_nine : (12:Int)^2+9^2=15^2 := by decide

/- If epsilon=p/q were one fixed price of a consumed field participant,
   both closed source-recoil experiments would require these equations. -/
theorem no_fixed_gravity_carrier_price (p q : Int) (positive : 0<q) :
    ¬ (10*p=2*q ∧ 18*p=6*q) := by omega

end Distinguishability
