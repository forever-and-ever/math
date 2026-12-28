import MatrixMortality.CyclicCuts

/-!
# Real overlap confines the traces

The determinant of the additive commutator stays fixed on replacing a letter
by its product with a preserving letter. The four-letter test still sees this
determinant after the separate traces have been forgotten.
-/

namespace MatrixMortality.OverlapTrace

open Matrix

local notation "Plane" => Matrix (Fin 2) (Fin 2) ℝ

/-- A shortening preserves the defect when the retained determinant is one. -/
theorem shorten (A B : Plane) :
    (A * B * B - B * (A * B)).det = (A * B - B * A).det * B.det := by
  rw [← det_mul, sub_mul, Matrix.mul_assoc B A B]

/-- The product of the two rotations tests every possible earlier cut
giving the current trace and defect. -/
theorem four (A B : Plane) :
    (A * A * (B * B)).trace =
      (A * B).trace ^ 2 - 2 * A.det * B.det + (A * B - B * A).det := by
  rw [CyclicCuts.fricke]
  simp only [trace_fin_two, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- At a preserving stop take the smaller of the two possible last traces.
The first trace is at least √(9/2), for which 53/25 suffices. -/
theorem window {a b c : ℝ} (floor : 53 / 25 ≤ a) (ab : a ≤ b) (bc : b ≤ c)
    (low : c ≤ a * b - c) (small : 4 - a ^ 2 - b ^ 2 - c ^ 2 + a * b * c < 1) :
    a < 3 ∧ b ^ 2 < 14 ∧ c ^ 2 < 32 := by
  have reduced : (a - 2) * (b ^ 2 - a - 2) < 1 := by
    have slack := mul_nonneg (sub_nonneg.mpr bc) (sub_nonneg.mpr (bc.trans low))
    linarith only [small, slack]
  have ha : a < 3 := by
    by_contra! large
    have aa := mul_nonneg (sub_nonneg.mpr large) (show 0 ≤ a + 2 by linarith)
    have bb := mul_nonneg (sub_nonneg.mpr ab) (show 0 ≤ b + a by linarith)
    have bound : 4 ≤ (a - 2) * (b ^ 2 - a - 2) :=
      calc
        4 = 1 * (4 : ℝ) := by ring
        _ ≤ _ := mul_le_mul (by linarith only [large]) (by linarith only [aa, bb])
          (by norm_num) (by linarith only [large])
    exact (not_lt_of_ge bound) (by linarith only [reduced])
  have hb : b ^ 2 < 14 := by
    by_contra! large
    have bound : 3 / 25 * 9 ≤ (a - 2) * (b ^ 2 - a - 2) :=
      mul_le_mul (by linarith only [floor]) (by linarith only [ha, large]) (by norm_num)
        (by linarith only [floor])
    linarith only [bound, reduced]
  have cap : 2 * c ≤ 3 * b := by
    have scale := mul_le_mul_of_nonneg_right ha.le (show 0 ≤ b by linarith)
    linarith only [scale, low]
  have square := mul_nonneg (sub_nonneg.mpr cap) (show 0 ≤ 3 * b + 2 * c by linarith)
  exact ⟨ha, hb, by linarith only [square, hb]⟩

private theorem flank {e u v : ℝ} (he : 1 ≤ e) (hv : 0 ≤ v)
    (lo : v ≤ u) (hi : u ≤ e * v) : (u + v) ^ 2 ≤ (e + 1) ^ 2 / e * (u * v) := by
  have ep : 0 < e := by linarith only [he]
  have a := mul_nonneg (sub_nonneg.mpr hi)
    (sub_nonneg.mpr (lo.trans (le_mul_of_one_le_left (hv.trans lo) he)))
  rw [div_mul_eq_mul_div, le_div_iff₀ ep]
  linarith only [a]

/-- In the mixed case the trace is a sum of two exponentials. Take
successive indices straddling their balance point. The two trace floors
bound the ratio of the exponentials as well as their sums. -/
theorem straddle {e u v : ℝ} (he : 1 < e) (base : 2 ≤ e ^ 2)
    (hv : 0 < v) (lo : v ≤ u) (hi : u ≤ e ^ 2 * v)
    (cost : (e ^ 2 - 1) * (u * v) ≤ 1)
    (first : 1 ≤ 2 * (u + v) ^ 2) (second : e ^ 2 ≤ 2 * (u + e ^ 2 * v) ^ 2) :
    e < 4 ∧ 2 * (u + v) ^ 2 ≤ 9 ∧ 2 * (u + e ^ 2 * v) ^ 2 ≤ 9 * e ^ 2 := by
  have ep : 0 < e := zero_lt_one.trans he
  have up := hv.trans_le lo
  have near : e ≤ 2 * (e + 1) ^ 2 * (u * v) := by
    rcases le_total u (e * v) with left | right
    · have bound := flank he.le hv.le lo left
      rw [div_mul_eq_mul_div, le_div_iff₀ ep] at bound
      linarith only [bound, mul_le_mul_of_nonneg_left first ep.le]
    · have next := flank he.le up.le hi (show e ^ 2 * v ≤ e * u by
        simpa only [sq, mul_assoc] using mul_le_mul_of_nonneg_left right ep.le)
      rw [div_mul_eq_mul_div, le_div_iff₀ ep] at next
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos ep)
      linarith only [next, mul_le_mul_of_nonneg_left second ep.le]
  have small : e < 4 := by
    have lower := mul_le_mul_of_nonneg_left near (show 0 ≤ e ^ 2 - 1 by linarith only [base])
    have upper := mul_le_mul_of_nonneg_left cost (show 0 ≤ 2 * (e + 1) ^ 2 by positivity)
    by_contra! large
    have excess := mul_nonneg (sub_nonneg.mpr large) (show 0 ≤ e ^ 2 + 2 * e + 3 by positivity)
    linarith only [lower, upper, excess, large]
  have far : 2 * ((e ^ 2 + 1) ^ 2 / e ^ 2 * (u * v)) ≤ 9 := by
    have bound := mul_le_mul_of_nonneg_left cost (show 0 ≤ 9 * e ^ 2 by positivity)
    have slack := mul_nonneg (sub_nonneg.mpr base)
      (show 0 ≤ (7 * e ^ 2 + 1) * (u * v) by positivity)
    rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos ep)]
    linarith only [bound, slack]
  have step := flank (one_le_pow₀ he.le) hv.le lo hi
  have other := flank (one_le_pow₀ he.le) up.le hi
    (mul_le_mul_of_nonneg_left lo (sq_nonneg e))
  have far' := mul_le_mul_of_nonneg_right far (sq_nonneg e)
  have other' : (e ^ 2 * v + u) ^ 2 ≤
      (e ^ 2 + 1) ^ 2 / e ^ 2 * (u * v) * e ^ 2 := by
    convert other using 1
    ring
  exact ⟨small, by linarith only [step, far], by linarith only [other', far']⟩

end MatrixMortality.OverlapTrace
