import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A reversing companion after a symmetric matrix

For a fixed last gap v the whole family expands one indefinite form.
The symmetric factors need not commute. In the prime-power test the
traces of the blocks satisfy a second-order recurrence; the first two
bounds propagate to the whole sequence.
-/

namespace MatrixMortality.ReversingGap

/-- One factor is the companion of trace v and determinant −1,
multiplied on the right by the symmetric matrix with rows (a,b),(b,d). -/
structure Block (v : ℝ) where
  /-- Upper left entry of the symmetric factor. -/
  a : ℝ
  /-- Its two off-diagonal entries. -/
  b : ℝ
  /-- Its lower right entry. -/
  d : ℝ
  /-- Either real eigenvalue of the whole block. -/
  r : ℝ
  left : 0 < a
  trace : 0 ≤ v*a + 2*b
  root : r^2 - (v*a + 2*b)*r + (b^2 - a*d) = 0

variable {v : ℝ}

/-- Twice the product of the coordinates after a shear by −v/2. -/
def mass (v : ℝ) (z : ℝ × ℝ) : ℝ := (2*z.1 - v*z.2)*z.2

/-- The action on columns, applying the companion last. -/
def move (p : Block v) (z : ℝ × ℝ) : ℝ × ℝ :=
  let y := p.a*z.1 + p.b*z.2
  (v*y + p.b*z.1 + p.d*z.2, y)

/-- No strictness is needed for the discriminant. -/
theorem balance (p : Block v) (z : ℝ × ℝ) :
    p.a * (mass v (move p z) - p.r^2 * mass v z) =
      (v*p.a + 2*p.b) * (p.a*z.1 + (p.b-p.r)*z.2)^2 := by
  unfold mass move
  dsimp only
  linear_combination (-2*z.2*(p.a*z.1 + p.b*z.2)) * p.root

private theorem step (p : Block v) (z : ℝ × ℝ) :
    p.r^2 * mass v z ≤ mass v (move p z) := by
  have gain : 0 ≤ p.a * (mass v (move p z) - p.r^2 * mass v z) := by
    rw [balance]
    exact mul_nonneg p.trace (sq_nonneg _)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right gain p.left)

/-- Gains multiply on the same quadratic form throughout the word. -/
theorem product (w : List (Block v)) (z : ℝ × ℝ) :
    (w.map Block.r).prod^2 * mass v z ≤
      mass v (w.foldl (fun x p => move p x) z) := by
  induction w generalizing z with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons, List.prod_cons, mul_pow, mul_comm (p.r^2), mul_assoc, List.foldl_cons]
    exact (mul_le_mul_of_nonneg_left (step p z) (sq_nonneg _)).trans (ih _)

/-- Trace threshold for determinant (−1)^(n+1) and cost M mⁿ. -/
noncomputable def hurdle (M m : ℝ) (n : ℕ) : ℝ := M*m^n - (-1)^n / (M*m^n)

private theorem advance {M m : ℝ} (hM : 0 < M) (hm : 0 < m) (n : ℕ) :
    hurdle M m (n+2) = (m - 1/m) * hurdle M m (n+1) + hurdle M m n := by
  unfold hurdle
  simp only [pow_succ]
  field_simp
  ring

/-- In the noncompact case it suffices to test the other gap alone
and its product with one copy of the repeated gap. -/
theorem propagate {M m u : ℝ} {t : ℕ → ℝ} (hM : 0 < M) (one : 1 ≤ m)
    (price : m - 1/m ≤ u)
    (recurrence : ∀ n, t (n+2) = u * t (n+1) + t n)
    (first : hurdle M m 0 ≤ t 0) (pair : hurdle M m 1 ≤ t 1)
    (pos : ∀ n, 0 ≤ t n) (n : ℕ) : hurdle M m n ≤ t n := by
  have hm := lt_of_lt_of_le zero_lt_one one
  suffices ∀ k, hurdle M m k ≤ t k ∧ hurdle M m (k+1) ≤ t (k+1) from (this n).1
  intro k
  induction k with
  | zero => exact ⟨first, pair⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [advance hM hm k, recurrence k]
    have cost : 0 ≤ m - 1/m := by
      have small := (div_le_iff₀ hm).mpr (show (1 : ℝ) ≤ 1*m by simpa using one)
      exact sub_nonneg.mpr (small.trans one)
    exact add_le_add ((mul_le_mul_of_nonneg_left ih.2 cost).trans
      (mul_le_mul_of_nonneg_right price (pos _))) ih.1

/-- A remote gap can be replaced by v when the product of the nearest
opposite gaps is at least four. Here r is the sum of the two tails. -/
theorem squeeze {u v w r : ℝ} (hu : 0 < u) (hv : 0 < v) (apart : 4 ≤ u*v)
    (tails : -(4/u) ≤ r ∧ r ≤ 4/v) (remote : v ≤ w ∨ w ≤ -(2*u+v)) :
    |v + r| ≤ |w + r| := by
  have left : 4/u ≤ v := (div_le_iff₀ hu).mpr (by rw [mul_comm]; exact apart)
  have right : 4/v ≤ u := (div_le_iff₀ hv).mpr apart
  rw [abs_of_nonneg (show 0 ≤ v + r by linarith [tails.1])]
  rcases remote with near | far
  · exact (add_le_add_left near r).trans (le_abs_self _)
  · exact (show v + r ≤ -(w + r) by linarith [tails.2]).trans (neg_le_abs _)

/-- For a compact repeated gap only two separate parity bounds are needed. -/
theorem parity {u : ℝ} {t : ℕ → ℝ} (hu : 0 ≤ u)
    (recurrence : ∀ n, t (n+2) = u * t (n+1) + t n)
    (pos : ∀ n, 0 ≤ t n) (n : ℕ) : t 0 ≤ t (2*n) ∧ t 1 ≤ t (2*n+1) := by
  have pair (j : ℕ) : t j ≤ t (j+2) := by
    rw [recurrence]
    exact le_add_of_nonneg_left (mul_nonneg hu (pos _))
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_right_comm _ 2 1]
    exact ⟨ih.1.trans (pair _), ih.2.trans (pair _)⟩

end MatrixMortality.ReversingGap
