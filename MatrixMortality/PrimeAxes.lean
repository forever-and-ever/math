import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Data.Rat.Cast.Order

/-!
# The terminal trace inequalities

In eigen-coordinates for the first letter, write the fixed points
of the other as 1 and r. The two trace comparisons after descent
force four disjoint domains on homogeneous columns.
-/

namespace MatrixMortality.PrimeAxes

variable {K : Type*} [Field K] {N : AbsoluteValue K ℚ} {u v r a c : K}
  (ultra : IsNonarchimedean N)

include ultra

private theorem diff {s t : K} (lt : N t < N s) : N (s-t) = N s := by
  have low : N (-t) < N s := by rwa [N.map_neg]
  rw [sub_eq_add_neg, ultra.add_eq_left_of_lt low]

private theorem sum (s t : K) : N (s-t) ≤ max (N s) (N t) := by
  rw [sub_eq_add_neg]
  exact (ultra _ _).trans (by rw [N.map_neg])

private theorem unit (hu : N u < 1) (hv : N v < 1) : N (1+u*v) = 1 := by
  have low : N (u*v) < N 1 := by
    rw [N.map_one, N.map_mul]
    exact (mul_le_of_le_one_left (N.nonneg _) hu.le).trans_lt hv
  rw [ultra.add_eq_left_of_lt low, N.map_one]

/-- A product longer than the difference of the two lengths forces
the second repeller strictly beyond both contractions. -/
theorem direct (hu : N u < 1) (hv : N v < 1)
    (strict : max (N u) (N v) * N (1-r) < N (u+v-r*(1+u*v))) :
    max (N u) (N v) < N r := by
  by_contra! small
  have low := small.trans_lt (max_lt hu hv)
  have eq := diff ultra (s := 1) (t := r) (by rwa [N.map_one])
  refine strict.not_ge ?_
  rw [eq, N.map_one, mul_one]
  refine (sum ultra _ _).trans (max_le (ultra u v) ?_)
  rw [N.map_mul, unit ultra hu hv, mul_one]
  exact small

/-- A long inverse product excludes the outward case. -/
theorem reverse (hu : N u < 1) (hv : N v < 1)
    (long : N (1-r) ≤ N (1+u*v-r*(u+v))) : N r ≤ 1 := by
  by_contra! large
  have gap := diff ultra (s := r) (t := 1) (by rwa [N.map_one])
  rw [N.map_sub 1, gap] at long
  have below : N (u+v) < 1 := (ultra u v).trans_lt (max_lt hu hv)
  have low : N (r*(u+v)) < N r := by
    rw [N.map_mul]
    exact mul_lt_of_lt_one_right ((by decide : (0:ℚ) < 1).trans large) below
  exact long.not_gt ((sum ultra _ _).trans_lt (max_lt ((unit ultra hu hv).trans_lt large) low))

omit ultra in
/-- Outside the negative domain, the positive letter enters the
positive domain. The inverse implication for the inverse letter
is the contrapositive. -/
theorem crossing (small : N u < N r) (live : a ≠ 0 ∨ c ≠ 0) (outside : N a ≤ N c) :
    N (u*a) < N r * N c := by
  have pos : 0 < N c := by
    rcases live with first | second
    · exact (N.pos first).trans_le outside
    · exact N.pos second
  rw [N.map_mul]
  exact (mul_le_mul_of_nonneg_left outside (N.nonneg u)).trans_lt
    (mul_lt_mul_of_pos_right small pos)

/-- The two domains in the first chart miss both domains in the second.
The coordinate change is [a:c] ↦ [r(a−c):a−r c]. -/
theorem separation (bound : N r ≤ 1) (inside : N a < N r * N c ∨ N c < N a) :
    N r * N (a-r*c) ≤ N (r*(a-c)) ∧ N (r*(a-c)) ≤ N (a-r*c) := by
  rw [N.map_mul]
  have le : N (r*c) ≤ N c := by
    rw [N.map_mul]
    exact mul_le_of_le_one_left (N.nonneg c) bound
  rcases inside with low | high
  · have smaller : N a < N (r*c) := by rwa [N.map_mul]
    rw [N.map_sub a c, diff ultra (smaller.trans_le le), N.map_sub a, diff ultra smaller,
      N.map_mul]
    exact ⟨mul_le_of_le_one_left (mul_nonneg (N.nonneg _) (N.nonneg _)) bound, le_rfl⟩
  · rw [diff ultra high, diff ultra (le.trans_lt high)]
    exact ⟨le_rfl, mul_le_of_le_one_left (N.nonneg a) bound⟩

end MatrixMortality.PrimeAxes
