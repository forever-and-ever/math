import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-!
# Exact trace growth at a directed prime

Strict dominance of one corner persists around a cycle of
coordinate changes. The trace norms multiply without loss.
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

private theorem Strong.corner (ha : Strong N a) (hb : Strong N b) :
    N ((a*b) 1 1) = N (a 1 1) * N (b 1 1) := by
  have small := cheaper ha.side hb.top.le ((N.nonneg _).trans_lt hb.diag)
  rw [← N.map_mul] at small
  rw [Matrix.mul_apply, Fin.sum_univ_two, ultra.add_eq_right_of_lt small, N.map_mul]

theorem Strong.mul (ha : Strong N a) (hb : Strong N b) : Strong N (a*b) := by
  have pos := (N.nonneg _).trans_lt hb.diag
  have up := (N.nonneg _).trans_lt ha.diag
  have via (x y : K) (h : N x < N (a 1 1)) (k : N y ≤ N (b 1 1)) :
      N (x*y) < N (a 1 1) * N (b 1 1) := cheaper h k pos
  have low (x : K) (h : N x < N (b 1 1)) :
      N (a 1 1*x) < N (a 1 1) * N (b 1 1) := by
    rw [N.map_mul]
    exact mul_lt_mul_of_pos_left h up
  have eq := ha.corner ultra hb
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

private theorem Strong.norm (ha : Strong N a) : N a.trace = N (a 1 1) := by
  rw [Matrix.trace_fin_two, ultra.add_eq_right_of_lt ha.diag]

private theorem packet {l : List (Matrix (Fin 2) (Fin 2) K)} (ne : l ≠ [])
    (ok : ∀ x ∈ l, Strong N x) :
    Strong N l.prod ∧ N l.prod.trace = (l.map fun x => N x.trace).prod := by
  induction l with
  | nil => exact (ne rfl).elim
  | cons x xs ih =>
    have hx := ok x List.mem_cons_self
    by_cases empty : xs = []
    · simp only [empty, List.prod_singleton, List.map_singleton, hx, and_self]
    obtain ⟨tail, eq⟩ := ih empty (fun y h => ok y (List.mem_cons_of_mem _ h))
    have all := hx.mul ultra tail
    rw [List.prod_cons, List.map_cons, List.prod_cons, ← eq, all.norm ultra, hx.corner ultra tail,
      hx.norm ultra, tail.norm ultra]
    exact ⟨all, rfl⟩

/-- The valuation costs of the blocks add exactly, including at the closing seam. -/
theorem traceProduct {l : List (Matrix (Fin 2) (Fin 2) K)} (ne : l ≠ [])
    (ok : ∀ x ∈ l, Strong N x) :
    N l.prod.trace = (l.map fun x => N x.trace).prod := (packet ultra ne ok).2

/-- No product can restore compact powers. -/
theorem exclusion {l : List (Matrix (Fin 2) (Fin 2) K)} (nonempty : l ≠ [])
    (ok : ∀ x ∈ l, Strong N x) :
    N l.prod.det < N l.prod.trace ^ 2 :=
  (packet ultra nonempty ok).1.trace ultra

omit ultra in
/-- The scaled coordinate z = s y. The three cases are staying at the
same axis, changing axes, and changing axes with reversed orientation. -/
theorem charts {s u r : K} (small : N u < N s) (ball : N s < 1) (sep : N s < N r) :
    Strong N !![u, 0; 0, 1] ∧
    Strong N !![u*r*s, -(u*r); s^2, -(r*s)] ∧
    (N r ≤ 1 → Strong N !![u*s, -(u*r); s^2, -s]) := by
  have pos := (N.nonneg _).trans_lt small
  have up := pos.trans sep
  have step := small.trans ball
  have low : N s ^ 2 < N s := by
    rw [pow_two]
    exact mul_lt_of_lt_one_right pos ball
  refine ⟨?_, ?_, fun bound => ?_⟩
  · constructor <;> simp [step]
  · constructor
    · change N (u*r*s) < N (-(r*s))
      rw [N.map_neg, mul_assoc, N.map_mul]
      exact mul_lt_of_lt_one_left (by rw [N.map_mul]; exact mul_pos up pos) step
    · change N (-(u*r)) < N (-(r*s))
      rw [N.map_neg, N.map_neg, N.map_mul, N.map_mul, mul_comm]
      exact mul_lt_mul_of_pos_left small up
    · change N (s^2) < N (-(r*s))
      rw [N.map_neg, N.map_pow, pow_two, N.map_mul]
      exact mul_lt_mul_of_pos_right sep pos
  · constructor
    · change N (u*s) < N (-s)
      rw [N.map_neg, N.map_mul]
      exact mul_lt_of_lt_one_left pos step
    · change N (-(u*r)) < N (-s)
      rw [N.map_neg, N.map_neg, N.map_mul]
      exact (mul_le_of_le_one_right (N.nonneg _) bound).trans_lt small
    · change N (s^2) < N (-s)
      rwa [N.map_neg, N.map_pow]

/-- A bridge carrying one chart infinity to the other is upper triangular.
Opposite clocks of matching speeds on either side have bounded trace norm,
even after a fixed change of chart across the closing seam. -/
theorem bridge {u v a b d : K} (same : N (v*u) = 1) (small : N v ≤ 1)
    (m : Matrix (Fin 2) (Fin 2) K) (n : ℕ) :
    let w := !![v^n, 0; 0, 1] * !![a, b; 0, d] * !![u^n, 0; 0, 1] * m
    N w.det = N (a*d*m.det) ∧
    N w.trace ≤ max (max (N (a*m 0 0)) (N (b*m 1 0))) (N (d*m 1 1)) := by
  have fixed : N ((v*u)^n) = 1 := by rw [N.map_pow, same, one_pow]
  have low : N (v^n) ≤ 1 := by
    rw [N.map_pow]
    exact pow_le_one₀ (N.nonneg _) small
  intro w
  have det : w.det = (v*u)^n * (a*d*m.det) := by
    simp only [w, Matrix.det_mul, mul_pow]
    simp [Matrix.det_fin_two]
    ring
  have tr : w.trace = (v*u)^n * (a*m 0 0) + v^n * (b*m 1 0) + d*m 1 1 := by
    simp [w, Matrix.trace_fin_two, Matrix.vecMul, dotProduct, Fin.sum_univ_two, mul_pow]
    ring
  rw [det, tr, N.map_mul, fixed, one_mul]
  refine ⟨rfl, (ultra _ _).trans (max_le_max ((ultra _ _).trans (max_le_max ?_ ?_)) le_rfl)⟩
  · rw [N.map_mul, fixed, one_mul]
  · rw [N.map_mul]
    exact mul_le_of_le_one_left (N.nonneg _) low

end MatrixMortality.PrimeReturn
