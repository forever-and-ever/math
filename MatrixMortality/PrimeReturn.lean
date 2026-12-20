import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Dominance in the one-compact-letter test

In the balanced chart every nonreturning block has the same strictly
dominant corner. The trace comparison then persists under arbitrary
nonempty products, with no restriction on the block parameters.
-/

namespace MatrixMortality.PrimeReturn

variable {K R : Type*} [Field K] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  (N : AbsoluteValue K R)

/-- Strict dominance of the second diagonal entry. -/
structure Strong (a : Matrix (Fin 2) (Fin 2) K) : Prop where
  diag : N (a 0 0) < N (a 1 1)
  top : N (a 0 1) < N (a 1 1)
  side : N (a 1 0) < N (a 1 1)

variable {N} {a b : Matrix (Fin 2) (Fin 2) K} (ultra : IsNonarchimedean N)

include ultra

/-- A block whose off-corner entries cost at most the square root
of the determinant norm is strong unless its powers are compact. -/
theorem block {t : R} (det : N a.det = t^2) (diag : N (a 0 0) ≤ t)
    (top : N (a 0 1) ≤ t) (side : N (a 1 0) ≤ t)
    (live : N a.det < N a.trace ^ 2) : Strong N a := by
  have high : t < N a.trace :=
    lt_of_pow_lt_pow_left₀ 2 (N.nonneg _) (det ▸ live)
  have corner : t < N (a 1 1) := by
    by_contra! le
    rw [Matrix.trace_fin_two] at high
    exact high.not_ge ((ultra _ _).trans (max_le diag le))
  exact ⟨diag.trans_lt corner, top.trans_lt corner, side.trans_lt corner⟩

omit ultra in
private theorem cheaper {w x y z : K} (h : N w < N y) (k : N x ≤ N z)
    (pos : 0 < N z) : N (w*x) < N y * N z := by
  rw [N.map_mul]
  exact (mul_le_mul_of_nonneg_left k (N.nonneg w)).trans_lt
    (mul_lt_mul_of_pos_right h pos)

theorem Strong.mul (ha : Strong N a) (hb : Strong N b) : Strong N (a*b) := by
  have pos := (N.nonneg _).trans_lt hb.diag
  have up := (N.nonneg _).trans_lt ha.diag
  have via (x y : K) (h : N x < N (a 1 1)) (k : N y ≤ N (b 1 1)) :
      N (x*y) < N (a 1 1) * N (b 1 1) := cheaper h k pos
  have low (x : K) (h : N x < N (b 1 1)) :
      N (a 1 1*x) < N (a 1 1) * N (b 1 1) := by
    rw [N.map_mul]
    exact mul_lt_mul_of_pos_left h up
  have eq : N ((a*b) 1 1) = N (a 1 1) * N (b 1 1) := by
    have small := via _ _ ha.side hb.top.le
    rw [← N.map_mul] at small
    rw [Matrix.mul_apply, Fin.sum_univ_two, ultra.add_eq_right_of_lt small, N.map_mul]
  constructor
  · rw [eq, Matrix.mul_apply, Fin.sum_univ_two]
    exact (ultra _ _).trans_lt (max_lt (via _ _ ha.diag hb.diag.le)
      (via _ _ ha.top hb.side.le))
  · rw [eq, Matrix.mul_apply, Fin.sum_univ_two]
    exact (ultra _ _).trans_lt (max_lt (via _ _ ha.diag hb.top.le)
      (via _ _ ha.top le_rfl))
  · rw [eq, Matrix.mul_apply, Fin.sum_univ_two]
    exact (ultra _ _).trans_lt (max_lt (via _ _ ha.side hb.diag.le) (low _ hb.side))

theorem Strong.trace (h : Strong N a) : N a.det < N a.trace ^ 2 := by
  have pos := (N.nonneg _).trans_lt h.diag
  rw [Matrix.trace_fin_two, ultra.add_eq_right_of_lt h.diag, Matrix.det_fin_two,
    sub_eq_add_neg, pow_two]
  refine (ultra _ _).trans_lt (max_lt (cheaper h.diag le_rfl pos) ?_)
  rw [N.map_neg]
  exact cheaper h.top h.side.le pos

/-- No product can restore compact powers. -/
theorem exclusion {l : List (Matrix (Fin 2) (Fin 2) K)} (nonempty : l ≠ [])
    (ok : ∀ x ∈ l, Strong N x) :
    N l.prod.det < N l.prod.trace ^ 2 := by
  refine Strong.trace ultra ?_
  induction l with
  | nil => exact (nonempty rfl).elim
  | cons x xs ih =>
    have hx := ok x List.mem_cons_self
    by_cases empty : xs = []
    · simpa only [empty, List.prod_singleton] using hx
    · rw [List.prod_cons]
      exact Strong.mul ultra hx (ih empty (fun y h => ok y (List.mem_cons_of_mem _ h)))

end MatrixMortality.PrimeReturn
