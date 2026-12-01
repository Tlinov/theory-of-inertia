import Distinguishability.ReturnWork

namespace Distinguishability

/- Multiplying the child/parent work decomposition by its positive
   denominators leaves this integer identity, channel by channel. -/
theorem two_child_work_decomposition (m n p q : Int) :
    (m+n)*(n*p*p+m*q*q) = m*n*(p+q)*(p+q)+(n*p-m*q)*(n*p-m*q) := by
  grind

theorem relative_return_work_nonnegative (m n p q : Int) :
    0 ≤ (n*p-m*q)*(n*p-m*q) := by
  by_cases h : 0 ≤ n*p-m*q
  · exact Int.mul_nonneg h h
  · have negative : 0 ≤ -(n*p-m*q) := by omega
    have positive := Int.mul_nonneg negative negative
    grind

theorem shared_return_rate_has_no_relative_work (m n p q : Int)
    (same : n*p=m*q) : (n*p-m*q)*(n*p-m*q)=0 := by
  simp [same]

theorem opposite_returns_keep_positive_internal_work (p : Int) :
    p*p + (-p)*(-p) = 2*(p*p) := by
  grind

theorem equal_children_exchange_preserves_work (p q : Int) :
    p*p+q*q=q*q+p*p := by omega

/- Exchanging only momentum words across unequal retained widths does not
   conserve work. The executor therefore requires the same return width. -/
theorem unequal_width_exchange_changes_work :
    (12: Int)*2*2+4*(-3)*(-3) ≠ 12*(-3)*(-3)+4*2*2 := by decide

end Distinguishability
