import MatrixMortality.TraceBarrier

/-!
# Balancing the gaps of a cyclic binary word

The two logarithmic derivatives of a positive-determinant step
transport a signed weight in opposite directions. A mixed second
difference then has a fixed sign. A strict lattice inequality on
incomparable placements excludes simultaneous doubles of both letters.
-/

namespace MatrixMortality.GapBalance

/-- Signed weight at a cut with column (1,x) and row (1,y). -/
noncomputable def weight (x y : ℝ) : ℝ := x*y / (1+x*y)^2

/-- Slope map on columns normalized at their first coordinate. -/
noncomputable def ray (a b c d x : ℝ) : ℝ := (c+d*x)/(a+b*x)

/-- Derivative of the log absolute output slope with respect to log absolute input slope. -/
noncomputable def speed (a b c d x : ℝ) : ℝ :=
  (a*d-b*c)*x / ((a+b*x)*(c+d*x))

variable {a b c d x y : ℝ}

private theorem reduce (u v y z : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) :
    weight (u/v) y * (z/(v*u)) = y*z/(v+u*y)^2 := by
  have sum : 1 + u/v*y = (v+u*y)/v := by
    rw [div_mul_eq_mul_div, add_div, div_self hv]
  unfold weight
  rw [sum, div_mul_eq_mul_div u v y, div_pow, div_div_eq_mul_div,
    div_mul_eq_mul_div (u*y) v, div_div, div_mul_div_comm]
  have unit : v^2*u ≠ 0 := mul_ne_zero (pow_ne_zero _ hv) hu
  rw [← mul_div_mul_left (y*z) ((v+u*y)^2) unit]
  congr 1 <;> ring

/-- The left and right propagations give the same contribution. -/
theorem transport (col : a+b*x ≠ 0) (row : a+c*y ≠ 0)
    (cx : c+d*x ≠ 0) (dy : b+d*y ≠ 0) :
    weight (ray a b c d x) y * speed a b c d x =
      weight x (ray a c b d y) * speed a c b d y := by
  have swap : weight x (ray a c b d y) = weight (ray a c b d y) x := by
    unfold weight
    rw [mul_comm x]
  rw [swap]
  unfold ray speed
  rw [reduce _ _ _ _ cx col, reduce _ _ _ _ dy row]
  congr 1 <;> ring

/-- Across one edge on either side of a segment, the two subtractions
each supply a factor of one minus a logarithmic derivative. -/
theorem corners (u v h k g t : ℝ) (step : u*h = v*k) :
    u*h*t - u*h*t*g - v*t + v*t*g = -v*t*(1-k)*(1-g) := by
  rw [step]
  ring

/-- Work with the sign of the objective chosen for minimization.
The next placement is shifted one gap round the circle and translated
by minus one. Zero gaps are double separators. -/
theorem separate {ι : Type*} (score : (ι → ℤ) → ℝ) (p q : ι → ℤ)
    (swap : (¬ p ≤ q) → (¬ q ≤ p) →
      score (p ⊓ q) + score (p ⊔ q) < score p + score q)
    (floor : score p ≤ score (p ⊓ q)) (ceil : score q ≤ score (p ⊔ q)) :
    (∀ i, 1 ≤ q i + 1 - p i) ∨ (∀ i, q i + 1 - p i ≤ 1) := by
  by_cases forward : p ≤ q
  · exact Or.inl fun i => by linarith only [forward i]
  · have backward : q ≤ p := by
      by_contra fail
      exact (not_lt_of_ge (add_le_add floor ceil)) (swap forward fail)
    exact Or.inr fun i => by linarith only [backward i]

end MatrixMortality.GapBalance
