import MatrixMortality.CongruenceBlindOrbit

/-!
# A binary pair that supplies an affine return and a strict real interval

The reflected fractional map and the affine toggle spell a homothety in
four letters. Both raw letters send a compact interval into itself, and
neither maps it onto itself.
-/

namespace MatrixMortality.ReturnPair

open scoped Matrix

/-- Affine reflection with contraction factor b. -/
def toggle (b : ℚ) := !![-b,1; 0,1]

/-- Lower left entry of the fractional reflection. -/
def tilt (a b : ℚ) := b - a - 3*a*b - a^2*b^2

/-- The second raw letter. -/
def gate (a b : ℚ) := !![-a*(1+a*b),a; tilt a b,a*(1+b)]

theorem gate_det (a b : ℚ) : (gate a b).det = -a*b*(1-a)^2 := by
  simp [gate, tilt, Matrix.det_fin_two]
  ring

/-- The exact word, including its scalar. -/
theorem return_word (a b : ℚ) :
    gate a b * toggle b * gate a b * gate a b =
      (a*b^2*(1-a)^3) • !![a,0;0,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gate, tilt, toggle, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The affine action in the finite chart. -/
def flip (b x : ℚ) := 1-b*x

/-- The denominator in the finite chart. -/
def den (a b x : ℚ) := tilt a b * x + a*(1+b)

/-- The numerator in the finite chart. -/
def num (a b x : ℚ) := a-a*(1+a*b)*x

variable {a b x : ℚ}

theorem flip_bounds (ha : 0 < a) (hb : 0 < b) (small : b < 1)
    (lo : -a ≤ x) (hi : x ≤ 1+a*b) :
    -a < flip b x ∧ flip b x ≤ 1+a*b := by
  unfold flip
  have sq : b^2 < 1 := by nlinarith
  constructor
  · nlinarith [mul_lt_mul_of_pos_left sq ha,mul_le_mul_of_nonneg_left hi hb.le]
  · nlinarith [mul_le_mul_of_nonneg_left lo hb.le]

private theorem gap (ha : 0 < a) (cut : 5*a ≤ 1) (hb : 0 < b) (small : b < 1) :
    0 < 1-4*a-a^2-a^3*b^2+a*b*(1-5*a) := by
  have sq : b^2 < 1 := by nlinarith
  have bound : a^2 ≤ a/5 := by nlinarith
  have cube : a^3 ≤ a^2/5 := by nlinarith [mul_le_mul_of_nonneg_left bound ha.le]
  nlinarith [mul_lt_mul_of_pos_left sq (pow_pos ha 3),mul_nonneg (mul_pos ha hb).le
    (sub_nonneg.mpr cut)]

/-- The denominator is positive including at both endpoints, and the image
misses both endpoints of the interval. -/
theorem gate_bounds (ha : 0 < a) (cut : 5*a ≤ 1) (hb : 0 < b) (small : b < 1)
    (lo : -a ≤ x) (hi : x ≤ 1+a*b) :
    0 < den a b x ∧ -a < num a b x / den a b x ∧ num a b x / den a b x < 1 := by
  have upper : 0 < den a b x - num a b x := by
    have slope : 0 < b*(1-3*a+a^2*(1-b)) :=
      mul_pos hb (add_pos_of_pos_of_nonneg (by linarith)
        (mul_nonneg (sq_nonneg a) (sub_nonneg.mpr small.le)))
    rw [show den a b x - num a b x =
      a^2*b*(a*b-a+3) + b*(1-3*a+a^2*(1-b))*(x+a) by unfold den num tilt; ring]
    exact add_pos_of_pos_of_nonneg
      (mul_pos (mul_pos (pow_pos ha 2) hb) (by nlinarith [mul_pos ha hb]))
      (mul_nonneg slope.le (by linarith))
  have lower : 0 < num a b x + a * den a b x := by
    have slope : 0 < a*(1+a*b-tilt a b) := by
      unfold tilt
      exact mul_pos ha (by nlinarith [mul_pos ha hb, sq_nonneg (a*b)])
    rw [show num a b x + a * den a b x =
      a*b*(1-4*a-a^2-a^3*b^2+a*b*(1-5*a)) + a*(1+a*b-tilt a b)*(1+a*b-x)
      by unfold den num tilt; ring]
    exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos ha hb) (gap ha cut hb small))
      (mul_nonneg slope.le (sub_nonneg.mpr hi))
  have pos : 0 < den a b x := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos ha.le h]
  exact ⟨pos,(lt_div_iff₀ pos).mpr (by linarith),(div_lt_iff₀ pos).mpr (by linarith)⟩

end MatrixMortality.ReturnPair
