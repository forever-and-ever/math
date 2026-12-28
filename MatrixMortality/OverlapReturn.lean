import Mathlib.LinearAlgebra.Matrix.Adjugate
import MatrixMortality.CyclicCuts

/-!
# Returning from a preserving stop

A change of retained letter admits a six-letter signed obstruction.
At the only stop with two unbounded primes, pair adjacent payments
and test each output row on five rays of a common cone.
-/

namespace MatrixMortality.OverlapReturn

open Matrix

local notation "Plane" => Matrix (Fin 2) (Fin 2) ℝ

/-- The obstruction trace in terms of the two product traces and the defect. -/
theorem switchTrace (A B : Plane) :
    (A * B.adjugate * A * B * A.adjugate * B).trace =
      A.det * B.det * (A * B).trace + (A * B - B * A).det * (A * B.adjugate).trace := by
  simp [det_fin_two, trace_fin_two, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The lower envelope at the two-prime stop, in units of 1/32. -/
noncomputable def gauge (x y : ℝ) : ℝ :=
  min (min (40*x + 12*y) (35*x + 7*y)) (min (32*x) (40*x - 4*y))

private def paid (a b q : ℤ) : Bool :=
  decide (44*q ≤ 2*a - 3*b ∧ 28*q ≤ a - b ∧ 224*q ≤ 7*a - 3*b ∧
    32*q ≤ a + 2*b ∧ 52*q ≤ 2*a + 7*b)

private theorem row {x y : ℝ} (lo : -3*x ≤ 2*y) (hi : 2*y ≤ 7*x)
    {a b q : ℤ} (pos : 0 ≤ q) (h : paid a b q = true) :
    q * gauge x y ≤ (a : ℝ)*x + b*y := by
  have rays : 44*(q : ℝ) ≤ 2*a - 3*b ∧ 28*(q : ℝ) ≤ a - b ∧
      224*(q : ℝ) ≤ 7*a - 3*b ∧ 32*(q : ℝ) ≤ a + 2*b ∧ 52*(q : ℝ) ≤ 2*a + 7*b := by
    exact_mod_cast of_decide_eq_true h
  obtain ⟨left, first, second, third, right⟩ := rays
  have pos' : (0 : ℝ) ≤ q := by exact_mod_cast pos
  have scale := mul_le_mul_of_nonneg_left (show gauge x y ≤
      min (40*x + 12*y) (35*x + 7*y) from min_le_left _ _) pos'
  have other := mul_le_mul_of_nonneg_left (show gauge x y ≤
      min (32*x) (40*x - 4*y) from min_le_right _ _) pos'
  rcases le_total y (-x) with far | closer
  · have bound := scale.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) pos')
    linarith only [bound, mul_nonneg (sub_nonneg.mpr far) (sub_nonneg.mpr left),
      mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr first)]
  rcases le_total (7*y) (-3*x) with near | higher
  · have bound := scale.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) pos')
    linarith only [bound, mul_nonneg (sub_nonneg.mpr near) (sub_nonneg.mpr first),
      mul_nonneg (sub_nonneg.mpr closer) (sub_nonneg.mpr second)]
  rcases le_total y (2*x) with middle | last
  · have bound := other.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) pos')
    linarith only [bound, mul_nonneg (sub_nonneg.mpr middle) (sub_nonneg.mpr second),
      mul_nonneg (sub_nonneg.mpr higher) (sub_nonneg.mpr third)]
  · have bound := other.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) pos')
    linarith only [bound, mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr third),
      mul_nonneg (sub_nonneg.mpr last) (sub_nonneg.mpr right)]

/-- An integer numerator and the denominator still to pay. -/
structure Gap where
  /-- First coordinate of the image of the first basis vector. -/
  a : ℤ
  /-- First coordinate of the image of the second basis vector. -/
  b : ℤ
  /-- Second coordinate of the image of the first basis vector. -/
  c : ℤ
  /-- Second coordinate of the image of the second basis vector. -/
  d : ℤ
  /-- The factor to recover on the gauge, after any saving at two. -/
  q : ℤ

private def couple (u v : Gap) : Gap :=
  ⟨2*(u.a*v.a + u.b*v.c), 2*(u.a*v.b + u.b*v.d),
   2*(u.c*v.a + u.d*v.c), 2*(u.c*v.b + u.d*v.d), u.q*v.q⟩

/-- Even gaps stand alone. An odd gap is followed by one more gap,
saving a factor of two on the product. -/
def steps : List Gap :=
  let even := [Gap.mk 6 2 20 7 2, Gap.mk 2 0 0 1 2, Gap.mk 14 (-2) (-20) 3 2]
  let odd := [Gap.mk 4 1 10 4 6, Gap.mk 8 (-1) (-10) 2 6]
  even ++ (even ++ odd).flatMap (fun u ↦ odd.map (couple u))

private def solvent (m : Gap) : Bool :=
  decide (0 < m.q) &&
    paid (40*m.a + 12*m.c) (40*m.b + 12*m.d) m.q &&
    paid (35*m.a + 7*m.c) (35*m.b + 7*m.d) m.q &&
    paid (32*m.a) (32*m.b) m.q &&
    paid (40*m.a - 4*m.c) (40*m.b - 4*m.d) m.q

private theorem certificate : steps.all solvent = true := by decide

/-- The two-prime gauge pays for every base step throughout the cone. -/
theorem payment {m : Gap} (mem : m ∈ steps) {x y : ℝ} (lo : -3*x ≤ 2*y) (hi : 2*y ≤ 7*x) :
    m.q * gauge x y ≤ gauge (m.a*x + m.b*y) (m.c*x + m.d*y) := by
  have law := List.all_eq_true.mp certificate m mem
  simp only [solvent, Bool.and_eq_true, decide_eq_true_eq] at law
  obtain ⟨⟨⟨⟨pos, first⟩, second⟩, third⟩, last⟩ := law
  have r₁ := row lo hi pos.le first
  have r₂ := row lo hi pos.le second
  have r₃ := row lo hi pos.le third
  have r₄ := row lo hi pos.le last
  push_cast at r₁ r₂ r₃ r₄
  exact le_min (le_min (by linarith only [r₁]) (by linarith only [r₂]))
    (le_min (by linarith only [r₃]) (by linarith only [r₄]))

end MatrixMortality.OverlapReturn
