import Distinguishability.MeasuredRatios

namespace Distinguishability

/-- Rational enclosure with outward arithmetic. Division is only defined when
    the denominator interval excludes zero. -/
abbrev RatioBounds := Rat × Rat

def boundsProduct (x y : RatioBounds) : RatioBounds :=
  let a := x.1*y.1
  let b := x.1*y.2
  let c := x.2*y.1
  let d := x.2*y.2
  (min (min a b) (min c d), max (max a b) (max c d))

def boundsQuotient (x y : RatioBounds) : Option RatioBounds :=
  if y.1 > 0 ∨ y.2 < 0 then some (boundsProduct x (1/y.2,1/y.1)) else none

def bisectRoot (x : Rat) : Nat → RatioBounds → RatioBounds
  | 0, ab => ab
  | n+1, (a,b) =>
    let m := (a+b)/2
    bisectRoot x n (if m*m ≤ x then (m,b) else (a,m))

theorem square_bisection_encloses (x a b : Rat) (n : Nat)
    (lo : a*a ≤ x) (hi : x ≤ b*b) :
    let ab := bisectRoot x n (a,b)
    ab.1*ab.1 ≤ x ∧ x ≤ ab.2*ab.2 := by
  induction n generalizing a b with
  | zero => exact ⟨lo,hi⟩
  | succ n ih =>
    simp only [bisectRoot]
    split <;> apply ih <;> grind

def pellPair : Nat → Int × Int
  | 0 => (1,1)
  | n+1 => let (p,q) := pellPair n; (p+2*q,p+q)

theorem sqrt_two_convergents (n : Nat) :
    let (p,q) := pellPair n
    0 < p ∧ 0 < q ∧ (p*p-2*q*q = 1 ∨ p*p-2*q*q = -1) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    simp only [pellPair]
    generalize pellPair n = pq at ih ⊢
    obtain ⟨p,q⟩ := pq
    dsimp at ih ⊢
    grind

def orderedBounds (a b : Rat) : RatioBounds := (min a b,max a b)

def sqrtTwoBounds (n : Nat) : RatioBounds :=
  let (p,q) := pellPair n
  orderedBounds ((p:Rat)/q) (((p+2*q:Int):Rat)/(p+q))

def positiveSqrtBounds (n : Nat) (x : RatioBounds) : Option RatioBounds :=
  if x.1 < 0 then none
  else if x = (2,2) then some (sqrtTwoBounds n)
  else some ((bisectRoot x.1 n (0,max 1 x.1)).1, (bisectRoot x.2 n (0,max 1 x.2)).2)

/-- Positive generalized continued fraction of the full turn, as in Table VI. -/
def brounckerTail (odd : Nat) : Nat → Rat
  | 0 => 0
  | n+1 => ((odd:Rat)^2)/(2+brounckerTail (odd+2) n)

def fullTurnBounds (n : Nat) : RatioBounds :=
  orderedBounds (8/(1+brounckerTail 1 n)) (8/(1+brounckerTail 1 (n+1)))

/-- Two consecutive alternating partial sums enclose atan(t), 0 ≤ t ≤ 1.
    For log(x), t=(x-1)/(x+1) gives a positive geometric tail when x ≥ 1. -/
def oddSeries (alternating : Bool) (t : Rat) : Nat → Rat
  | 0 => 0
  | n+1 => oddSeries alternating t n +
    (if alternating && n%2==1 then -1 else 1)*t^(2*n+1)/(2*n+1:Nat)

def atanBounds (n : Nat) (t : Rat) : RatioBounds :=
  orderedBounds (oddSeries true t n) (oddSeries true t (n+1))

def positiveLogBounds (n : Nat) (x : Rat) : RatioBounds :=
  let large := if x < 1 then 1/x else x
  let t := (large-1)/(large+1)
  let l := 2*oddSeries false t n
  let h := l+2*t^(2*n+1)/((2*n+1:Nat)*(1-t*t))
  if x < 1 then (-h,-l) else (l,h)

/-- acos(x)/turn on the physical weak-angle branch 0 ≤ x ≤ 1. -/
def weakTurnBounds (n : Nat) (x : RatioBounds) : Option RatioBounds := do
  if x.1 < 0 ∨ 1 < x.2 then none else
    let low := (1-x.2)/(1+x.2)
    let high := (1-x.1)/(1+x.1)
    let t ← positiveSqrtBounds n (low,high)
    boundsQuotient (2*(atanBounds n t.1).1,2*(atanBounds n t.2).2) (fullTurnBounds n)

def expPartial (x : Rat) : Nat → Rat × Rat
  | 0 => (1,1)
  | n+1 => let (s,t) := expPartial x n; let u := t*x/(n+1:Nat); (s+u,u)

/-- (5-x) exp(x)-5 decreases on [4,5]. For n≥8 the omitted exponential
    series at a midpoint in this bracket is at most twice its first term. -/
def wienBisect (terms : Nat) : Nat → RatioBounds → RatioBounds
  | 0, ab => ab
  | n+1, (a,b) =>
    let m := (a+b)/2
    let (s,t) := expPartial m (8+terms)
    let upper := s+2*t*m/(9+terms:Nat)
    if 5 < (5-m)*s then wienBisect terms n (m,b)
    else if (5-m)*upper < 5 then wienBisect terms n (a,m)
    else (a,b)

def wienPeakBounds (n : Nat) := wienBisect n n (4,5)

theorem analytic_branch_controls :
    (boundsQuotient (1,1) (-1,1) = none) ∧ positiveSqrtBounds 4 (-1,2) = none ∧
    weakTurnBounds 4 (1,2) = none ∧
    (sqrtTwoBounds 3).1^2 < 2 ∧ 2 < (sqrtTwoBounds 3).2^2 ∧
    4 < (wienPeakBounds 4).1 ∧ (wienPeakBounds 4).2 ≤ 5 := by decide +kernel

end Distinguishability
