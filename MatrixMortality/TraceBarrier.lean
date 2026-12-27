import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Trace barriers for two positive matrices

With each integer matrix divided by the modulus of its determinant,
a strict trace test in the preserving orientation buys a whole step
of size det. This pays for deleting an adjacent repeat, in opposite
directions for the two inequalities.
-/

namespace MatrixMortality.TraceBarrier

open Matrix

local notation "Plane" => Matrix (Fin 2) (Fin 2) ℝ

/-- The trace surplus at eigenvalue one. -/
noncomputable def gap (X : Plane) : ℝ := X.trace - (1 + X.det)

variable (X Y : Plane)

/-- Cayley–Hamilton at a cyclic cut with a repeated block. -/
theorem twice : (X * (X * Y)).trace = X.trace * (X * Y).trace - X.det * Y.trace := by
  simp only [trace_fin_two, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem surplus :
    gap (X * (X * Y)) = gap (X * Y) +
      ((X.trace - 1) * (X * Y).trace - X.det * (Y.trace - (1 - X.det) * Y.det)) := by
  unfold gap
  rw [twice, det_mul, det_mul]
  ring

/-- For a reversing repeat the three shorter gaps have nonnegative
coefficients whenever the trace is positive and both determinants
have modulus at most one. -/
theorem reverse :
    gap (X * (X * Y)) =
      X.trace * gap (X * Y) + (-X.det) * gap Y + (1 + X.det * Y.det) * gap X := by
  rw [surplus]
  unfold gap
  rw [det_mul]
  ring

/-- A strict preserving letter in the upper test has trace at most one. -/
theorem upper (step : X.trace ≤ 1) (d : 0 ≤ X.det)
    (weight : (1 - X.det) * Y.det ≤ Y.trace) (xy : 0 ≤ (X * Y).trace)
    (short : gap (X * Y) ≤ 0) : gap (X * (X * Y)) ≤ 0 := by
  rw [surplus]
  exact add_nonpos short (sub_nonpos.mpr
    ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr step) xy).trans
      (mul_nonneg d (sub_nonneg.mpr weight))))

/-- A strict preserving letter in the lower test has a spare det
beyond the threshold. An entrywise test on pairs buys the factor two. -/
theorem lower (step : 1 + 2 * X.det ≤ X.trace) (d : 0 ≤ X.det) (small : X.det ≤ 1)
    (pos : 0 ≤ Y.det) (xy : 0 ≤ (X * Y).trace) (cone : Y.trace ≤ 2 * (X * Y).trace)
    (short : 0 ≤ gap (X * Y)) : 0 ≤ gap (X * (X * Y)) := by
  have charge : X.det * (Y.trace - (1 - X.det) * Y.det) ≤
      (X.trace - 1) * (X * Y).trace := by
    calc
      _ ≤ X.det * Y.trace :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg (sub_nonneg.mpr small) pos)) d
      _ ≤ X.det * (2 * (X * Y).trace) := mul_le_mul_of_nonneg_left cone d
      _ = 2 * X.det * (X * Y).trace := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [step]) xy
  rw [surplus]
  exact add_nonneg short (sub_nonneg.mpr charge)

/-- Adjacent letters suffice for the cone hypothesis at any cut. -/
theorem next (Z : Plane) (cone : ∀ i j, Y i j ≤ 2 * (X * Y) i j)
    (pos : ∀ i j, 0 ≤ Z i j) : (Y * Z).trace ≤ 2 * (X * (Y * Z)).trace := by
  rw [← Matrix.mul_assoc]
  unfold Matrix.trace
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [diag_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (cone _ _) (pos _ _)

/-- The rank-one part of a tight preserving letter meets every power
of its partner on the correct side if it meets just the first. The sign
s selects the side; u is the signed determinant of the partner. -/
theorem contact (s u t : ℝ) (f : ℕ → ℝ) (base : f 0 = 1)
    (recurrence : ∀ n, f (n+2) = t * f (n+1) - u * f n)
    (first : 0 ≤ s * (f 1 - 1)) (side : 0 ≤ s * (t - 1 - u))
    (tr : 0 ≤ t) (pos : ∀ n, 0 ≤ f n) (n : ℕ) : 0 ≤ s * (f n - 1) := by
  by_cases hp : 0 ≤ u
  · have diff (k : ℕ) : 0 ≤ s * (f (k+1) - f k) := by
      induction k with
      | zero =>
        rw [base]
        exact first
      | succ k ih =>
        rw [recurrence k]
        calc
          0 ≤ u * (s * (f (k+1) - f k)) + s * (t - 1 - u) * f (k+1) :=
            add_nonneg (mul_nonneg hp ih) (mul_nonneg side (pos _))
          _ = _ := by ring
    induction n with
    | zero => simp [base]
    | succ n ih =>
      calc
        0 ≤ s * (f (n+1) - f n) + s * (f n - 1) := add_nonneg (diff n) ih
        _ = _ := by ring
  · have two (k : ℕ) : 0 ≤ s * (f k - 1) ∧ 0 ≤ s * (f (k+1) - 1) := by
      induction k with
      | zero => exact ⟨by simp [base], first⟩
      | succ k ih =>
        refine ⟨ih.2, ?_⟩
        rw [recurrence k]
        calc
          0 ≤ t * (s * (f (k+1) - 1)) + (-u) * (s * (f k - 1)) + s * (t - 1 - u) :=
            add_nonneg (add_nonneg (mul_nonneg tr ih.2)
              (mul_nonneg (neg_nonneg.mpr (le_of_not_ge hp)) ih.1)) side
          _ = _ := by ring
    exact (two n).1

end MatrixMortality.TraceBarrier
