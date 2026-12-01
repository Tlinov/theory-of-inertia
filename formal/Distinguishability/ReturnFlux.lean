import Distinguishability.ReturnGeometry

namespace Distinguishability

/- A carrier's signed crossings telescope even when its route loops. -/
def routeCrossings : Bool → List Bool → Int
  | _, [] => 0
  | first, next :: rest => cutContribution first next 1 + routeCrossings next rest

def routeEnd : Bool → List Bool → Bool
  | first, [] => first
  | _, next :: rest => routeEnd next rest

theorem route_crossings_telescope (first : Bool) (rest : List Bool) :
    routeCrossings first rest = cutContribution first (routeEnd first rest) 1 := by
  induction rest generalizing first with
  | nil => cases first <;> simp [routeCrossings,routeEnd,cutContribution]
  | cons next rest ih =>
    simp only [routeCrossings, routeEnd, ih]
    cases first <;> cases next <;> cases routeEnd _ rest <;> decide

theorem outward_route_has_unit_flux (rest : List Bool)
    (outside : routeEnd true rest = false) : routeCrossings true rest = 1 := by
  rw [route_crossings_telescope, outside]
  rfl

theorem closed_route_has_zero_net_flux (first : Bool) (rest : List Bool)
    (closed : routeEnd first rest = first) : routeCrossings first rest = 0 := by
  rw [route_crossings_telescope, closed]
  cases first <;> rfl

/- The four sign classes in the manuscript enumerate the integer shell.
   These identities certify their polynomial simplification; enumeration
   of the classes themselves is the separate combinatorial argument. -/
theorem shell_sign_class_sum (r : Int) :
    12 + 24*(r-1) + 4*(r-1)*(r-2) + 6*(r-1)*(r-1) = 10*r*r+2 := by
  grind

theorem cut_sign_class_sum (r : Int) :
    84 + 120*(r-1) + 12*(r-1)*(r-2) + 24*(r-1)*(r-1) = 36*r*r+36*r+12 := by
  grind

/- Subtracting the two actual directed port counts gives the holding
   difference plus the finite local-word remainder. No field solve. -/
theorem port_flux_holding_identity
    (degree visitsLeft visitsRight countLeft countRight residueLeft residueRight : Int)
    (left : degree*countLeft = visitsLeft + residueLeft)
    (right : degree*countRight = visitsRight + residueRight) :
    degree*(countLeft-countRight) = visitsLeft-visitsRight+residueLeft-residueRight := by
  simp only [Int.mul_sub]
  omega

theorem port_flux_remainder_bound (degree left right : Int)
    (hl : -degree < left ∧ left < degree)
    (hr : -degree < right ∧ right < degree) :
    -(2*degree) < left-right ∧ left-right < 2*degree := by
  omega

end Distinguishability
