import Mathlib.Data.Nat.Basic

/-!
# Integer inequalities for moving strips

A period has q steps and a floor rise of p. In relative heights the
transition is a suffix sum. Three periods applied to the all-ones
vector supply the weights for testing the fourth.
-/

namespace MatrixMortality.MovingStrips

private def rise (p q j : ℕ) := p*j/q

private def width (h c p q j : ℕ) := rise p q (j+h) - rise p q j + c

private def step (h c p q j : ℕ) (v : List ℕ) : List ℕ :=
  let tails := v.scanr (· + ·) 0
  let shift := 1 + (rise p q (j+1) - rise p q j)
  (List.range (width h c p q j)).map fun i => tails.getD (i-shift) 0

private def period (h c p q : ℕ) (v : List ℕ) :=
  (List.range q).foldr (step h c p q) v

private def smaller (x y : ℕ × ℕ) : ℕ × ℕ :=
  if x.1*y.2 ≤ y.1*x.2 then x else y

/-- Minimum ratio of the fourth to third iterates, with the
denominator zero marking a failed positivity or width check. -/
def ratio (h c p q : ℕ) : ℕ × ℕ :=
  let next := period h c p q
  let start := List.replicate (width h c p q 0) 1
  let v := next (next (next start))
  let w := next v
  if v.length = w.length ∧ v.all (· > 0) then
    let pairs := List.zip w v
    pairs.foldl smaller (pairs.headD (0,0))
  else (0,0)

/-- Check both the entropy inequality and the rate with 86/233
in place of log base three of 3/2. The absent return has e = f = 0. -/
def passes (a s p q e f : ℕ) : Bool :=
  let h := a-1
  let up := ratio a 2 p q
  let down := if e = 0 then (1,1) else ratio h 0 e f
  let m := a*p+q
  let n := if e = 0 then 1 else h*e-f
  let j := if e = 0 then 2 else 3
  0 < p && 0 < q && (if e = 0 then f == 0 else 0 < f && 2*f ≤ h*e) &&
    0 < up.2 && 0 < down.2 &&
    (up.1^j)^n * down.1^m > (2^m)^n * ((up.2^j)^n * down.2^m) &&
    233*(a+s)*(j*p*n*h) > 233*(a+s)*(e*m*h+m*n) + 86*m*n*h

/-- All exceptional orders below the uniform path estimate. -/
theorem table : 3^147 < 2^(233:ℕ) ∧
    passes 3 26 10 9 0 0 ∧
    passes 4 5 3 4 0 0 ∧
    passes 5 3 4 7 0 0 ∧
    passes 6 3 4 9 0 0 ∧
    passes 7 2 5 13 0 0 ∧
    passes 8 1 9 7 3 2 ∧
    passes 9 1 2 2 4 3 ∧
    passes 10 0 4 5 7 4 ∧
    passes 11 0 4 5 1 1 ∧
    passes 12 0 2 3 1 1 ∧
    passes 13 0 1 2 3 2 ∧
    passes 14 0 1 2 1 1 ∧
    passes 15 0 1 2 2 3 ∧
    passes 16 0 1 2 1 2 ∧
    passes 17 0 1 3 2 1 ∧
    passes 18 0 1 3 1 1 ∧
    passes 19 0 1 2 1 3 ∧
    passes 20 0 1 3 1 2 ∧
    passes 21 0 1 3 1 2 ∧
    passes 22 0 1 4 1 1 ∧
    passes 23 0 1 4 1 1 ∧
    passes 24 0 1 3 1 3 := by
  decide +kernel

end MatrixMortality.MovingStrips
