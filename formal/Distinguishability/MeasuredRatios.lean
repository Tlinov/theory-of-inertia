import Std

namespace Distinguishability

def cfDigits : Nat → Rat → List Int
  | 0, _ => []
  | k+1, x =>
    let a := x.floor
    a :: (if x = (a : Rat) then [] else cfDigits k (1/(x-a)))

/-- Inclusion certificate for a whole closed interval. Inverting the positive
    remainder reverses the endpoints. Terminating fractions have no tail. -/
def certifyCF : List Int → Rat → Rat → Bool
  | [], _, _ => true
  | a::rest, lo, hi =>
    decide (lo.floor = a ∧ hi.floor = a) &&
    (rest.isEmpty || (decide ((a : Rat) < lo) && certifyCF rest (1/(hi-a)) (1/(lo-a))))

theorem positive_reciprocal_order (x y : Rat) (hx : 0 < x) (hxy : x ≤ y) :
    1/y ≤ 1/x := by
  have hy : 0 < y := by grind
  have hn : 0 ≤ 1/y := by
    have := Rat.inv_pos.mpr hy
    simpa [Rat.div_def] using Rat.le_of_lt this
  apply Rat.le_of_mul_le_mul_right _ hx
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hx)]
  have h := Rat.mul_le_mul_of_nonneg_left hxy hn
  rwa [Rat.div_mul_cancel (Rat.ne_of_gt hy)] at h

theorem certified_cf_on_whole_interval (ds : List Int) (lo x hi : Rat)
    (left : lo ≤ x) (right : x ≤ hi) (h : certifyCF ds lo hi = true) :
    cfDigits ds.length x = ds := by
  induction ds generalizing lo x hi with
  | nil => rfl
  | cons a rest ih =>
    simp only [certifyCF, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hl,hh⟩, tail⟩ := h
    have fl := Rat.floor_monotone left
    have fh := Rat.floor_monotone right
    have eq : x.floor = a := by omega
    simp only [List.length_cons, cfDigits, eq, List.cons.injEq, true_and]
    by_cases empty : rest = []
    · subst rest; split <;> rfl
    · have live : rest.isEmpty = false := by cases rest <;> simp_all
      simp only [live, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at tail
      have hx : (a : Rat) < x := by grind
      split
      · grind
      apply ih _ _ _ _ _ tail.2
      · exact positive_reciprocal_order _ _ (by grind) (by grind)
      · exact positive_reciprocal_order _ _ (by grind) (by grind)

structure MeasuredRatio where
  label : String
  numerator : Int
  denominator : Nat
  uncertainty : Nat
  centralPrefix : List Int
  intervalPrefix : List Int
  deriving Repr

/-- 2022 CODATA adjustment. The uncertainty is one published standard
    uncertainty in the same integer shares as the signed central numerator.
    Continued fractions are of the magnitude. -/
def measuredRatios : List MeasuredRatio := [
  ⟨"alpha_inverse",137035999177,10^9,21,[137,27,1,3,1,1,18,1,7],[137,27,1,3,1,1]⟩,
  ⟨"proton_electron",1836152673426,10^9,32,[1836,6,1,1,4,1,1,34,2,1,23],[1836,6,1,1,4,1,1]⟩,
  ⟨"neutron_electron",183868366200,10^8,74,[1838,1,2,6,4,1,8,3,1,2,16],[1838,1,2,6,4,1]⟩,
  ⟨"muon_electron",2067682827,10^7,46,[206,1,3,3,5,1,14,17],[206,1,3,3,5,1]⟩,
  ⟨"tau_electron",347723,100,23,[3477,4,2,1,7],[3477]⟩,
  ⟨"electron_g",-200231930436092,10^14,36,[2,431,6,9,2,2,6,1],[2,431,6,9,2,2,6]⟩,
  ⟨"proton_g",55856946893,10^10,16,[5,1,1,2,2,2,1,1,9,1,4,1],[5,1,1,2,2,2,1,1,9,1,4,1]⟩,
  ⟨"neutron_g",-382608552,10^8,90,[3,1,4,1,2,1,1315],[3,1,4,1,2,1]⟩,
  ⟨"muon_g",-200233184123,10^11,82,[2,428,1,5,2,11],[2,428,1,5,2]⟩,
  ⟨"proton_neutron_moment",-145989802,10^8,34,[1,2,5,1,2,1,3,5],[1,2,5,1,2,1,3,5]⟩]

def referenceBounds (v : MeasuredRatio) : Rat × Rat :=
  (((v.numerator : Rat)-v.uncertainty)/v.denominator,
   ((v.numerator : Rat)+v.uncertainty)/v.denominator)

def magnitudeBounds (v : MeasuredRatio) : Rat × Rat :=
  let (l,h) := referenceBounds v
  if v.numerator < 0 then (-h,-l) else (l,h)

theorem measured_centers_and_intervals_certified :
    (measuredRatios.all fun v =>
      let x : Rat := (v.numerator.natAbs : Rat)/v.denominator
      let (l,h) := magnitudeBounds v
      decide (0 < v.denominator ∧ 0 < l ∧ l ≤ x ∧ x ≤ h) &&
      (cfDigits v.centralPrefix.length x == v.centralPrefix) &&
      certifyCF v.intervalPrefix l h) = true := by decide +kernel

theorem measured_interval_reads (v : MeasuredRatio) (hv : v ∈ measuredRatios) (x : Rat)
    (hl : (magnitudeBounds v).1 ≤ x) (hh : x ≤ (magnitudeBounds v).2) :
    cfDigits v.intervalPrefix.length x = v.intervalPrefix := by
  have h := List.all_eq_true.mp measured_centers_and_intervals_certified v hv
  simp only [Bool.and_eq_true] at h
  exact certified_cf_on_whole_interval _ _ _ _ hl hh h.2

end Distinguishability
