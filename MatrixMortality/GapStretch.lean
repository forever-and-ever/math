import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common quadratic form for arbitrary signed gaps

No order or sign restriction is placed on the traces. A real root
of the characteristic polynomial pays its entire square on the
same quadratic form, even at a repeated eigenvalue.
-/

namespace MatrixMortality.GapStretch

/-- The region where this form is positive has two opposite lifts. -/
def mass (d : ℝ) (v : ℝ × ℝ) : ℝ := v.1^2 - d*v.2^2

/-- Companion matrix of trace t and determinant d. -/
def move (d t : ℝ) (v : ℝ × ℝ) : ℝ × ℝ := (t*v.1-d*v.2, v.1)

/-- The whole real eigenvalue contributes, not just a minimum row sum. -/
theorem balance (d t r : ℝ) (v : ℝ × ℝ) (root : r^2 - t*r + d = 0) :
    r^2 * (mass d (move d t v) - r^2 * mass d v) =
      d * (r^2 + d) * (v.1 - r*v.2)^2 := by
  unfold mass move
  dsimp only
  linear_combination (2*d*r*v.1*v.2 - (r*t+r^2+d)*v.1^2) * root

private theorem step {d t r : ℝ} (pos : 0 < d) (root : r^2 - t*r + d = 0)
    (v : ℝ × ℝ) : r^2 * mass d v ≤ mass d (move d t v) := by
  have live : r ≠ 0 := by
    intro zero
    rw [zero] at root
    simp [pos.ne'] at root
  have gain : 0 ≤ r^2 * (mass d (move d t v) - r^2 * mass d v) := by
    rw [balance d t r v root]
    positivity
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right gain (sq_pos_of_ne_zero live))

/-- The gain multiplies along an arbitrary list of traces with real roots. -/
theorem product {d : ℝ} (pos : 0 < d) (w : List (ℝ × ℝ)) (v : ℝ × ℝ)
    (roots : ∀ p ∈ w, p.2^2 - p.1*p.2 + d = 0) :
    (w.map Prod.snd).prod^2 * mass d v ≤
      mass d (w.foldl (fun u p => move d p.1 u) v) := by
  induction w generalizing v with
  | nil => simp
  | cons p ps ih =>
    have head := step pos (roots p List.mem_cons_self) v
    have tail := ih (move d p.1 v) fun q h => roots q (List.mem_cons_of_mem p h)
    rw [List.map_cons, List.prod_cons, mul_pow, mul_comm (p.2^2), mul_assoc, List.foldl_cons]
    exact (mul_le_mul_of_nonneg_left head (sq_nonneg _)).trans tail

end MatrixMortality.GapStretch
