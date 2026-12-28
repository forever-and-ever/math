import MatrixMortality.Counterflow

/-!
# An arithmetic test on two copies of one block

Transport the column forwards from the start and the row backwards
from the end. If both off-diagonal contacts are on the same side and
the outer directions are close, an integral inverse forces a unit root.
-/

namespace MatrixMortality.SquareTrace

open Matrix

private theorem snap {t d : ℝ} {k : ℤ} (small : |t - 1 - d| < |d|)
    (grid : t - 1 - d = k * d) : t = 1 + d := by
  have zero : k = 0 := by
    by_contra ne
    have bound : (1 : ℝ) ≤ |(k : ℝ)| := by
      exact_mod_cast (show (1 : ℤ) ≤ |k| by
        have pos := abs_pos.mpr ne
        omega)
    rw [grid, abs_mul] at small
    nlinarith [abs_nonneg d]
  rw [zero, Int.cast_zero, zero_mul] at grid
  linarith

private theorem erase {a b d t : ℝ} {k : ℤ}
    (left : 1 ≤ a) (right : 1 ≤ b) (small : |d| ≤ 1)
    (price : t = a + d * b) (gap : a * b - 1 < |d|)
    (grid : t - 1 - d = k * d) : t = 1 + d := by
  have pay : |t - 1 - d| ≤ a * b - 1 := by
    rw [show t - 1 - d = (a - 1) + d * (b - 1) by linarith]
    calc
      _ ≤ |a - 1| + |d * (b - 1)| := abs_add_le _ _
      _ = (a - 1) + |d| * (b - 1) := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr left),
          abs_of_nonneg (sub_nonneg.mpr right)]
      _ ≤ a * b - 1 := by nlinarith
  exact snap (pay.trans_lt gap) grid

/-- Signed area of two rows or two columns. -/
noncomputable def area (x y : Fin 2 → ℝ) : ℝ := x 0 * y 1 - x 1 * y 0

variable (P : Matrix (Fin 2) (Fin 2) ℝ) (x y : Fin 2 → ℝ)

private theorem square :
    (y ⬝ᵥ (P *ᵥ (P *ᵥ x))) ^ 2 - (y ⬝ᵥ (P *ᵥ x)) * (y ⬝ᵥ (P *ᵥ (P *ᵥ (P *ᵥ x)))) =
      P.det * (area (y ᵥ* P) y * area x (P *ᵥ x)) := by
  simp only [area, mulVec, vecMul, dotProduct, Fin.sum_univ_two, det_fin_two]
  ring

private theorem price :
    y ⬝ᵥ (P *ᵥ (P *ᵥ (P *ᵥ x))) =
      (P 0 0 + P 1 1) * (y ⬝ᵥ (P *ᵥ (P *ᵥ x))) - P.det * (y ⬝ᵥ (P *ᵥ x)) := by
  simp only [mulVec, dotProduct, Fin.sum_univ_two, det_fin_two]
  ring

/-- On a square of a graph loop, unit diagonal contacts and two
support inequalities imply an exact trace equality whenever the
area product is small and the inverse has integral trace and determinant. -/
theorem contact
    (unit : y ⬝ᵥ (P *ᵥ (P *ᵥ x)) = 1)
    (left : 1 ≤ y ⬝ᵥ (P *ᵥ x))
    (right : 1 ≤ y ⬝ᵥ (P *ᵥ (P *ᵥ (P *ᵥ x))))
    (small : |P.det| ≤ 1)
    (close : |area (y ᵥ* P) y * area x (P *ᵥ x)| < 1)
    (nz : P.det ≠ 0)
    (grid : ∃ k : ℤ, P 0 0 + P 1 1 - 1 - P.det = k * P.det) :
    P 0 0 + P 1 1 = 1 + P.det := by
  obtain ⟨k, hk⟩ := grid
  have cost := price P x y
  rw [unit, mul_one] at cost
  refine erase right left small ?_ ?_ hk
  · linarith
  · have det := square P x y
    rw [unit, one_pow, mul_comm (y ⬝ᵥ (P *ᵥ x))] at det
    have below := mul_lt_mul_of_pos_left close (abs_pos.mpr nz)
    rw [← abs_mul, ← det, mul_one] at below
    linarith [(abs_lt.mp below).1]

/-- On the other side of one, half the area suffices. -/
theorem ceiling
    (unit : y ⬝ᵥ (P *ᵥ (P *ᵥ x)) = 1)
    (left : y ⬝ᵥ (P *ᵥ x) ∈ Set.Icc (0 : ℝ) 1)
    (right : y ⬝ᵥ (P *ᵥ (P *ᵥ (P *ᵥ x))) ∈ Set.Icc (0 : ℝ) 1)
    (small : |P.det| ≤ 1)
    (close : |area (y ᵥ* P) y * area x (P *ᵥ x)| < 1 / 2)
    (nz : P.det ≠ 0)
    (grid : ∃ k : ℤ, P 0 0 + P 1 1 - 1 - P.det = k * P.det) :
    P 0 0 + P 1 1 = 1 + P.det := by
  obtain ⟨k, hk⟩ := grid
  refine snap ?_ hk
  let a := y ⬝ᵥ (P *ᵥ (P *ᵥ (P *ᵥ x)))
  let b := y ⬝ᵥ (P *ᵥ x)
  have gap : 2 * (1 - b * a) < |P.det| := by
    have det := square P x y
    rw [unit, one_pow] at det
    have below := mul_lt_mul_of_pos_left close (abs_pos.mpr nz)
    rw [← abs_mul, ← det] at below
    change 2 * (1 - (y ⬝ᵥ (P *ᵥ x)) * (y ⬝ᵥ (P *ᵥ (P *ᵥ (P *ᵥ x))))) < _
    linarith [(abs_lt.mp below).2]
  have cost := price P x y
  rw [unit, mul_one] at cost
  rw [show P 0 0 + P 1 1 - 1 - P.det = (a - 1) + P.det * (b - 1) by
    dsimp only [a, b]
    linarith]
  calc
    _ ≤ |a - 1| + |P.det * (b - 1)| := abs_add_le _ _
    _ = (1 - a) + |P.det| * (1 - b) := by
      rw [abs_mul, abs_sub_comm a, abs_sub_comm b,
        abs_of_nonneg (sub_nonneg.mpr right.2), abs_of_nonneg (sub_nonneg.mpr left.2)]
    _ ≤ 2 * (1 - b * a) := by
      nlinarith [mul_le_mul_of_nonneg_right left.2 right.1,
        mul_le_mul_of_nonneg_left right.2 left.1, left.2]
    _ < _ := gap

end MatrixMortality.SquareTrace
