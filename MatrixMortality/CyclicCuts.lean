import MatrixMortality.TraceBarrier

/-!
# Opposite orders at two cuts of a word

Normalize both factors at their own Perron roots. A loss in the
product makes the additive commutator have positive determinant.
The same determinant, computed on the two cyclic products, compares
the orders of their positive column and row lines.
-/

namespace MatrixMortality.CyclicCuts

open Matrix

local notation "Plane" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Ray" => Fin 2 → ℝ

variable (X Y : Plane)

/-- Fricke's trace identity for the determinant of the additive commutator. -/
theorem fricke :
    (X * Y - Y * X).det = X.trace * Y.trace * (X * Y).trace - (X * Y).trace^2 -
      X.trace^2 * Y.det - Y.trace^2 * X.det + 4 * X.det * Y.det := by
  simp only [det_fin_two, trace_fin_two, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Each matrix has Perron root one. The first factor on the right
is the trace of a product of two positive multiples of projectors. -/
theorem split (hx : X.trace = 1 + X.det) (hy : Y.trace = 1 + Y.det) :
    (X * Y - Y * X).det = ((X * Y).trace - X.det - Y.det) *
      (1 + X.det * Y.det - (X * Y).trace) := by
  rw [fricke, hx, hy]
  ring

private theorem first (hx : X.trace = 1 + X.det) (hy : Y.trace = 1 + Y.det)
    (px : ∀ i j, 0 < (X - X.det • (1 : Plane)) i j)
    (py : ∀ i j, 0 < (Y - Y.det • (1 : Plane)) i j) :
    0 < (X * Y).trace - X.det - Y.det := by
  have identity : ((X - X.det • (1 : Plane)) * (Y - Y.det • (1 : Plane))).trace =
      (X * Y).trace - X.det - Y.det := by
    rw [sub_mul, mul_sub, mul_smul_comm, mul_one, smul_mul_assoc, one_mul, trace_sub,
      trace_sub, trace_smul, trace_smul, trace_sub, trace_smul, hx, hy]
    simp only [trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
    ring
  rw [← identity, trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_two]
  exact add_pos (add_pos (mul_pos (px _ _) (py _ _)) (mul_pos (px _ _) (py _ _)))
    (add_pos (mul_pos (px _ _) (py _ _)) (mul_pos (px _ _) (py _ _)))

/-- Oriented area of two columns (or two rows). -/
def area (x y : Ray) : ℝ := x 0 * y 1 - x 1 * y 0

/-- The two cyclic products have the same second eigenvalue. After
subtracting it, their rank-one parts have the indicated factorizations. -/
theorem opposite (x y r s : Ray) (hx : X.trace = 1 + X.det) (hy : Y.trace = 1 + Y.det)
    (px : ∀ i j, 0 < (X - X.det • (1 : Plane)) i j)
    (py : ∀ i j, 0 < (Y - Y.det • (1 : Plane)) i j)
    (loss : (X * Y).trace < 1 + X.det * Y.det)
    (cuts : X * Y - Y * X = vecMulVec x r - vecMulVec y s) :
    area x y * area r s < 0 := by
  have gain : 0 < (X * Y - Y * X).det := by
    rw [split X Y hx hy]
    exact mul_pos (first X Y hx hy px py) (sub_pos.mpr loss)
  have order : (X * Y - Y * X).det = -(area x y * area r s) := by
    rw [cuts]
    simp only [det_fin_two, Matrix.sub_apply, vecMulVec_apply, area]
    ring
  exact neg_pos.mp (order ▸ gain)

end MatrixMortality.CyclicCuts
