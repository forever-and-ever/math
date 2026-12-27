import MatrixMortality.TraceBarrier

/-!
# A reversing letter and a diagonal step

Work in a real eigenbasis of the preserving letter. After a rescaling,
the off-diagonals of the reversing letter are equal or opposite. In
each case a single indefinite form pays for the Perron roots of every
block, including a block with no diagonal steps.
-/

namespace MatrixMortality.ReversingRun

variable {b c e p q r : ℝ} (x y : ℝ)

/-- Opposite signs: use the difference of squares for both letters. -/
theorem skew (root : (b-r)*(r-e) = c^2) (side : 0 < b-r) (tr : 0 ≤ b+e) :
    r^2 * (x^2 - y^2) ≤ (b*x + c*y)^2 - (-c*x + e*y)^2 := by
  have identity :
      (b-r) * ((b*x + c*y)^2 - (-c*x + e*y)^2 - r^2 * (x^2 - y^2)) =
        (b+e) * ((b-r)*x + c*y)^2 := by
    linear_combination ((b-r)*x^2 + (r+e)*y^2) * root
  have gain : 0 ≤ (b-r) * ((b*x + c*y)^2 - (-c*x + e*y)^2 - r^2 * (x^2 - y^2)) := by
    rw [identity]
    exact mul_nonneg tr (sq_nonneg _)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right gain side)

/-- The symmetric reversing matrix, as a quadratic form. -/
def form (b c e x y : ℝ) : ℝ := b*x^2 + 2*c*x*y + e*y^2

private theorem energy (root : r * (p*b+q*e-r) = p*q*(b*e-c^2)) :
    form b c e (p*(b*x+c*y)) (q*(c*x+e*y)) - r^2 * form b c e x y =
      (p*b+q*e) * (p*(b*x+c*y)^2 + q*(c*x+e*y)^2 - r * form b c e x y) := by
  unfold form
  linear_combination (b*x^2 + 2*c*x*y + e*y^2) * root

/-- Equal signs: the form of the reversing letter works after
any number of steps of the diagonal letter. -/
theorem symmetric (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (tr : 0 ≤ p*b+q*e) (neg : p*b+q*e-r < 0)
    (root : r * (p*b+q*e-r) = p*q*(b*e-c^2)) :
    r^2 * form b c e x y ≤ form b c e (p*(b*x+c*y)) (q*(c*x+e*y)) := by
  let s := p*b+q*e-r
  have factor : 0 < (r-s)*p*q := mul_pos (mul_pos (sub_pos.mpr (neg.trans hr)) hp) hq
  have identity :
      (r-s)*p*q * (p*(b*x+c*y)^2 + q*(c*x+e*y)^2 - r * form b c e x y) =
        -s * (q*(p*(b*x+c*y)-r*x)^2 + p*(q*(c*x+e*y)-r*y)^2) := by
    dsimp only [s, form]
    linear_combination r * (q*x^2 + p*y^2) * root
  have hs : 0 < -s := neg_pos.mpr neg
  have gain : 0 ≤ (r-s)*p*q * (p*(b*x+c*y)^2 + q*(c*x+e*y)^2 - r * form b c e x y) := by
    rw [identity]
    exact mul_nonneg hs.le (add_nonneg (mul_nonneg hq.le (sq_nonneg _))
      (mul_nonneg hp.le (sq_nonneg _)))
  refine sub_nonneg.mp ?_
  rw [energy x y root]
  exact mul_nonneg tr (nonneg_of_mul_nonneg_right gain factor)

/-- Once the successive trace gaps stop decreasing they stay
nondecreasing. No eigenvalue approximation is required for the test. -/
theorem rising (t u : ℝ) (f : ℕ → ℝ) (v : ℝ)
    (recurrence : ∀ n, f (n+2) = t * f (n+1) - u * f n)
    (price : 1 + u ≤ t) (hu : 0 ≤ u) (pos : ∀ n, 0 ≤ f n)
    (k : ℕ) (start : f k - (1 + u^k*v) ≤ f (k+1) - (1 + u^(k+1)*v))
    (n : ℕ) (bound : k ≤ n) :
    f n - (1 + u^n*v) ≤ f (n+1) - (1 + u^(n+1)*v) := by
  induction n, bound using Nat.le_induction with
  | base => exact start
  | succ n _ ih =>
    rw [recurrence n, pow_succ u (n+1)]
    have cost := mul_nonneg (sub_nonneg.mpr price) (pos (n+1))
    have earlier := mul_le_mul_of_nonneg_left ih hu
    rw [pow_succ u n] at earlier ⊢
    linarith only [cost, earlier]

end MatrixMortality.ReversingRun
