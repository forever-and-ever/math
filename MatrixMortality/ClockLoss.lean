import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Tactic.Ring

/-!
# The constant coefficient on a cycle of projective clocks

Measure the constant column against the largest coefficient of
either row. An integral bridge of unit determinant preserves the
denominator of this ratio, even with a delay on one row. On a
closed sequence of ratios the bottom corner must always be a unit.
-/

namespace MatrixMortality.ClockLoss

variable {K R : Type*} [Field K] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  (N : AbsoluteValue K R)

/-- A change of coordinates with an integral inverse at this place. -/
structure Bridge (a b c d : K) : Prop where
  left : N a ≤ 1
  right : N b ≤ 1
  bottom : N c ≤ 1
  corner : N d ≤ 1
  unit : N (a*d-b*c) = 1

/-- The constant term is on the attracting axis. Its size relative
to the largest coefficient in the pair is r. -/
structure Reading (f g : ℕ → K) (r : R) : Prop where
  axis : f 0 = 0
  pos : 0 < r
  peak : ∃ m, 0 < m ∧ N (g 0) = r*m ∧
    (∀ i, N (f i) ≤ m ∧ N (g i) ≤ m) ∧ ∃ i, max (N (f i)) (N (g i)) = m

variable {N} {a b c d x y : K} {f g u v : ℕ → K} {r s : R}
  (ultra : IsNonarchimedean N)

include ultra

private theorem blend (ha : N a ≤ 1) (hb : N b ≤ 1) (x y : K) :
    N (a*x+b*y) ≤ max (N x) (N y) := by
  refine (ultra _ _).trans (max_le_max ?_ ?_)
  · rw [N.map_mul]
    exact mul_le_of_le_one_left (N.nonneg _) ha
  · rw [N.map_mul]
    exact mul_le_of_le_one_left (N.nonneg _) hb

/-- A bridge preserves the maximum of the two entry sizes. -/
theorem Bridge.width (w : Bridge N a b c d) (x y : K) :
    max (N (a*x+b*y)) (N (c*x+d*y)) = max (N x) (N y) := by
  refine le_antisymm (max_le (blend ultra w.left w.right x y)
    (blend ultra w.bottom w.corner x y)) (max_le ?_ ?_)
  · have h := blend ultra w.corner (N.map_neg b ▸ w.right : N (-b) ≤ 1)
      (a*x+b*y) (c*x+d*y)
    rwa [show d*(a*x+b*y)+ -b*(c*x+d*y) = (a*d-b*c)*x by ring, N.map_mul,
      w.unit, one_mul] at h
  · have h := blend ultra (N.map_neg c ▸ w.bottom : N (-c) ≤ 1) w.left
      (a*x+b*y) (c*x+d*y)
    rwa [show -c*(a*x+b*y)+a*(c*x+d*y) = (a*d-b*c)*y by ring, N.map_mul,
      w.unit, one_mul] at h

/-- Shift the repelling row by k places after the bridge. -/
theorem transport (w : Bridge N a b c d) (source : Reading N f g r)
    (target : Reading N u v s) (k : ℕ) (blank : ∀ j < k, u j = 0)
    (top : ∀ i, u (i+k) = a*f i+b*g i) (base : ∀ i, v i = c*f i+d*g i) :
    s = N d * r := by
  obtain ⟨m,pm,rm,lm,i,hi⟩ := source.peak
  obtain ⟨n,_,sn,ln,j,hj⟩ := target.peak
  have pair (i : ℕ) :
      max (N (u (i+k))) (N (v i)) = max (N (f i)) (N (g i)) := by
    rw [top, base, w.width ultra]
  have down (t : ℕ) : max (N (u (t+k))) (N (v t)) ≤ m :=
    (pair t).trans_le (max_le (lm t).1 (lm t).2)
  have rise : N (u j) ≤ m := by
    by_cases early : j < k
    · rw [blank j early, map_zero]
      exact pm.le
    · have eq : j-k+k = j := Nat.sub_add_cancel (le_of_not_gt early)
      exact eq ▸ (le_max_left _ _).trans (down (j-k))
  have same : n = m := le_antisymm
    (hj.symm.trans_le (max_le rise ((le_max_right _ _).trans (down j))))
    ((hi.symm.trans (pair i).symm).trans_le (max_le (ln (i+k)).1 (ln i).2))
  refine mul_right_cancel₀ pm.ne' ?_
  calc
    s*m = N (v 0) := by rw [sn, same]
    _ = N d*r*m := by rw [base, source.axis, mul_zero, zero_add, N.map_mul, rm, mul_assoc]

omit ultra in
/-- A return path can only lose further relative size. -/
theorem contact (w : Bridge N a b c d) (step : s = N d*r)
    (pos : 0 < r) (back : r ≤ s) : N d = 1 :=
  le_antisymm w.corner (le_of_mul_le_mul_right (by rw [one_mul, ← step]; exact back) pos)

end MatrixMortality.ClockLoss
