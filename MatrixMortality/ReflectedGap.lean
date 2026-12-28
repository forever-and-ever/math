import MatrixMortality.ReversingGap

/-!
# Reflected products of reversing gaps

A connector between two symmetric pivots transports one indefinite
form to the other. Test its gain on the trip out and back. Two local
comparisons replace odd runs by even ones and shorten strict squares.
-/

namespace MatrixMortality.ReflectedGap

/-- Symmetric pivot scaled to determinant −1. -/
structure Pivot where
  /-- Top left. -/
  a : ℝ
  /-- Off diagonal. -/
  b : ℝ
  /-- Bottom right. -/
  c : ℝ
  unit : a*c - b^2 = -1

/-- The quadratic form of the inverse pivot. -/
def energy (u : Pivot) (z : ℝ × ℝ) : ℝ :=
  -u.c*z.1^2 + 2*u.b*z.1*z.2 - u.a*z.2^2

private def turn (u : Pivot) (z : ℝ × ℝ) : ℝ × ℝ :=
  (u.a*z.1 + u.b*z.2, u.b*z.1 + u.c*z.2)

private theorem pivot (u : Pivot) (z : ℝ × ℝ) :
    energy u (turn u z) = u.a*z.1^2 + 2*u.b*z.1*z.2 + u.c*z.2^2 := by
  simp only [energy, turn]
  linear_combination -(u.a*z.1^2 + 2*u.b*z.1*z.2 + u.c*z.2^2) * u.unit

/-- For a connector P, store the symmetric matrix Pᵀ u P
and a nonnegative eigenvalue of v Pᵀ u P. -/
structure Bridge (u v : Pivot) where
  /-- The connector on columns. -/
  act : ℝ × ℝ → ℝ × ℝ
  /-- Top left after pullback. -/
  d : ℝ
  /-- Off diagonal after pullback. -/
  e : ℝ
  /-- Bottom right after pullback. -/
  f : ℝ
  pull (z : ℝ × ℝ) : u.a*(act z).1^2 + 2*u.b*(act z).1*(act z).2 + u.c*(act z).2^2 =
    d*z.1^2 + 2*e*z.1*z.2 + f*z.2^2
  /-- Gain on the reflected word. -/
  gain : ℝ
  nonneg : 0 ≤ gain
  left : 0 < d + gain*v.c
  root : gain^2 - (v.a*d + 2*v.b*e + v.c*f)*gain - (d*f - e^2) = 0

variable {u v : Pivot}

/-- Apply the connector and then the destination pivot. -/
def cross (p : Bridge u v) (z : ℝ × ℝ) : ℝ × ℝ := turn u (p.act z)

/-- Exact saturation along one line. -/
theorem reflection (p : Bridge u v) (z : ℝ × ℝ) :
    (p.d + p.gain*v.c) * (energy u (cross p z) - p.gain * energy v z) =
      ((p.d + p.gain*v.c)*z.1 + (p.e - p.gain*v.b)*z.2)^2 := by
  rw [cross, pivot, p.pull, energy]
  linear_combination (p.gain*z.2)^2 * v.unit - z.2^2 * p.root

/-- A compatible sequence of bridges with the product of their gains. -/
inductive Chain : Pivot → Pivot → ℝ → (ℝ × ℝ → ℝ × ℝ) → Prop where
  | stay (u : Pivot) : Chain u u 1 id
  | step {u v w : Pivot} {g : ℝ} {m : ℝ × ℝ → ℝ × ℝ}
      (p : Bridge u v) (tail : Chain v w g m) : Chain u w (p.gain*g) (cross p ∘ m)

/-- No common pivot or sign assumption on the vector is needed. -/
theorem transport {g : ℝ} {m : ℝ × ℝ → ℝ × ℝ}
    (path : Chain u v g m) (z : ℝ × ℝ) : g * energy v z ≤ energy u (m z) := by
  induction path with
  | stay => simp
  | @step u v w g m p _ ih =>
    have localGain : p.gain * energy v (m z) ≤ energy u (cross p (m z)) := by
      refine sub_nonneg.mp (nonneg_of_mul_nonneg_right ?_ p.left)
      rw [reflection]
      exact sq_nonneg _
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih p.nonneg).trans localGain

/-- The price of one discounted gap covers either deletion or doubling.
The input r is the bilinear gain before normalization. -/
theorem odd {s t x r c : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (box : s*t ≤ 3/4)
    (hx : 8/7 ≤ x) (eval : r * (1 + s*t) = x + s + t) :
    c ≤ 4/3*r ∨ x*r + 1 ≤ 4/3*c*r := by
  have pair : 2*(s*t) ≤ s+t := by
    by_contra! bad
    have prod := mul_nonneg hs ht
    nlinarith [sq_nonneg (s-t), mul_self_lt_mul_self (add_nonneg hs ht) bad]
  have lower : (8 : ℝ)/7 ≤ r := by
    refine le_of_mul_le_mul_right ?_ (show 0 < 1 + s*t by positivity)
    rw [eval]
    nlinarith [mul_nonneg hs ht]
  have pos : 0 ≤ r := by linarith
  by_cases cheap : c ≤ 4/3*r
  · exact Or.inl cheap
  refine Or.inr ?_
  have bound : x*r + 1 ≤ (4/3)*(4/3*r)*r := by
    rcases le_total r 2 with small | large
    · have sharp : x ≤ r := by nlinarith [mul_nonneg (sub_nonneg.mpr small) (mul_nonneg hs ht)]
      nlinarith [mul_le_mul_of_nonneg_right sharp pos]
    · have sharp : x ≤ 7/4*r - 3/2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr large) (sub_nonneg.mpr box)]
      nlinarith [mul_le_mul_of_nonneg_right sharp pos]
  exact bound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_of_not_ge cheap) (by norm_num)) pos)

/-- If the one-letter test has integer slack g ≥ 1, the square U has
U² − U = ((g+1)U − I)/v². Check the numerator on the slope box. -/
theorem shorten {s t x v g : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (box : s*t ≤ 1)
    (hx : 0 ≤ x) (cost : 2 ≤ v) (slack : 1 ≤ g)
    (grid : v*x^2 = (v-1)^2 + g) :
    v*(1 + s*t) ≤ (g+1)*(x^2 + 1 + x*(s+t) + s*t) := by
  have room : v - 2 ≤ x^2 := by
    refine le_of_mul_le_mul_left ?_ (show 0 < v by linarith)
    rw [grid]
    linarith
  calc
    _ ≤ 2*(x^2 + 1 + x*(s+t) + s*t) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr cost) (sub_nonneg.mpr box),
        mul_nonneg hx (add_nonneg hs ht)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end MatrixMortality.ReflectedGap
