import Distinguishability.CollectiveWork

namespace Distinguishability

/- The added constitutive premise is preservation of the complete rectangle
   of mutual returns. The four binary contacts alone do not imply it.
   These integer statements clear all positive observational denominators.
   They do not presuppose an energy, force, external clock or mass variable. -/

theorem counter_return_rectangle (a b : Int) :
    (a+b)*(a+b) - (a-b)*(a-b) = 4*(a*b) := by grind

theorem counter_return_positive (a b : Int) (ha : 0 < a) (hb : 0 < b) :
    0 < a+b ∧ -(a+b) < a-b ∧ a-b < a+b := by omega

theorem elastic_rebinding_condition (a b r s : Int)
    (retained : (a+r)*(b-s)=a*b) : (a+r)*s=b*r := by grind

theorem return_transfer_energy (a b r s : Int) :
    a+b+r = (a+r)+(b-s)+s := by omega

theorem return_transfer_momentum (a b r s : Int) :
    a-b+r = ((a+r)-(b-s))-s := by omega

theorem elastic_return_work (a b r s : Int)
    (retained : (a+r)*(b-s)=a*b) :
    (r-s)*(2*(a+b)+r-s) = (r+s)*(2*(a-b)+r+s) := by grind

theorem two_word_work (a b c d : Int) (retained : a*b=c*d) :
    ((c+d)-(a+b))*((c+d)+(a+b)) =
      ((c-d)-(a-b))*((c-d)+(a-b)) := by grind

theorem source_emission_energy (a b r : Int) :
    a+b = (a-r)+b+r := by omega

theorem source_emission_momentum (a b r : Int) :
    a-b = ((a-r)-b)+r := by omega

theorem closed_source_target_balance (a b x y r s : Int) :
    (a+b)+(x+y) = ((a+r)+(b-s))+((x-r)+y)+s := by omega

theorem capture_and_radiation_balance (a b c d r s : Int) :
    (a+b)+(c+d) = (a+c-r)+(b+d-s)+r+s := by omega

theorem rest_word_identity (n : Int) :
    (n+n)*(n+n)=4*(n*n) := by grind

theorem retained_word_work_factor (w d n : Int)
    (retained : w*w-d*d=4*n*n) :
    (w-2*n)*(w+2*n)=d*d := by grind

theorem retained_word_cannot_below_rest (a b n : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 0 ≤ n) (retained : a*b=n*n) :
    2*n ≤ a+b := by
  have square : 0 ≤ (a-b)*(a-b) := by
    by_cases h : 0 ≤ a-b
    · exact Int.mul_nonneg h h
    · have h' : 0 ≤ -(a-b) := by omega
      have hs := Int.mul_nonneg h' h'
      grind
  by_cases h : 2*n ≤ a+b
  · exact h
  · have gap : 0 < 2*n-(a+b) := by omega
    have span : 0 < 2*n+(a+b) := by omega
    have positive := Int.mul_pos gap span
    grind

/- An explicitly executable recoil family: n=k(k+1); k+1 arrivals,
   k outgoing residents; final cohorts (k+1)^2 and k^2. -/
theorem small_recoil_cohorts (k : Int) :
    k*(k+1)+(k+1)=(k+1)*(k+1) ∧ k*(k+1)-k=k*k := by grind

theorem small_recoil_retains_links (k : Int) :
    ((k+1)*(k+1))*(k*k)=(k*(k+1))*(k*(k+1)) := by grind

theorem small_recoil_word (k : Int) :
    (k+1)*(k+1)+k*k=2*(k*(k+1))+1 := by grind

theorem small_recoil_direction (k : Int) :
    (k+1)*(k+1)-k*k=2*k+1 := by grind

theorem small_recoil_inertial_estimate (k : Int) :
    (2*k+1)*(2*k+1)=2*(2*(k*(k+1)))+1 := by grind

/- For n>0 and K=W-2n>=0: P^2/(4n)=K+K^2/(4n).
   Thus the error of the quadratic kinetic law is explicit and positive. -/
theorem low_recoil_work_error (w d n : Int)
    (retained : w*w-d*d=4*n*n) :
    d*d=4*n*(w-2*n)+(w-2*n)*(w-2*n) := by grind

/- Proper return word ratio q=2n/W and drift v/c=D/W. -/
theorem return_clock_transport_budget (w d n : Int)
    (retained : w*w-d*d=4*n*n) :
    (2*n)*(2*n)+d*d=w*w := by grind

end Distinguishability
