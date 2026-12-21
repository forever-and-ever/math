import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring

/-!
# The period of a compact letter

Two images of the same ball by the blocks Y Xⁱ and Y Xʲ either
coincide or are disjoint. The test uses the norm of the recurrence
coefficient at the difference i−j, not the individual block lengths.
All distances are divided by the diameter of the original ball.
-/

namespace MatrixMortality.PrimeGap

variable {K R : Type*} [Field K] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {N : AbsoluteValue K R} (ultra : IsNonarchimedean N)

include ultra

private theorem unit {t z : K} (ht : N t < 1) (hz : N z ≤ 1) : N (1+t*z) = 1 := by
  have small : N (t*z) < N 1 := by
    rw [N.map_one, N.map_mul]
    exact (mul_le_of_le_one_right (N.nonneg _) hz).trans_lt ht
  rw [ultra.add_eq_left_of_lt small, N.map_one]

/-- A fractional linear perturbation of a constant fills the closed ball
of radius the norm of its linear coefficient. -/
theorem sweep {a t c y : K} (ht : N t < 1) :
    (∃ z, N z ≤ 1 ∧ y = c + a*z/(1+t*z)) ↔ N (y-c) ≤ N a := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    have one := unit ultra ht hz
    have nz : 1+t*z ≠ 0 := N.pos_iff.mp (one.symm ▸ zero_lt_one)
    rw [add_sub_cancel_left]
    calc
      _ = N (a*z/(1+t*z)) * N (1+t*z) := by rw [one, mul_one]
      _ ≤ N a := by
        rw [← N.map_mul, div_mul_cancel₀ _ nz, N.map_mul]
        exact mul_le_of_le_one_right (N.nonneg _) hz
  · intro close
    by_cases zero : a = 0
    · have le : N (y-c) ≤ 0 := by simpa [zero] using close
      have eq := sub_eq_zero.mp (N.eq_zero.mp (le.antisymm (N.nonneg _)))
      exact ⟨0, by simp, by simp [eq]⟩
    have tiny : N (-(t*(y-c))) < N a := by
      rw [N.map_neg, N.map_mul]
      exact (mul_le_mul_of_nonneg_left close (N.nonneg _)).trans_lt
        (mul_lt_of_lt_one_left (N.pos zero) ht)
    have norm : N (a-t*(y-c)) = N a := by
      rw [sub_eq_add_neg, ultra.add_eq_left_of_lt tiny]
    have nz : a-t*(y-c) ≠ 0 := N.pos_iff.mp (norm.symm ▸ N.pos zero)
    let z := (y-c)/(a-t*(y-c))
    have sol : z*(a-t*(y-c)) = y-c := div_mul_cancel₀ _ nz
    have hz : N z ≤ 1 := by
      refine le_of_mul_le_mul_right ?_ (N.pos nz)
      rw [← N.map_mul, sol, one_mul, norm]
      exact close
    have good : 1+t*z ≠ 0 := N.pos_iff.mp ((unit ultra ht hz).symm ▸ zero_lt_one)
    refine ⟨z, hz, ?_⟩
    rw [← sub_eq_iff_eq_add', eq_div_iff good]
    calc
      (y-c)*(1+t*z) = y-c + (a*z - z*(a-t*(y-c))) := by ring
      _ = a*z := by rw [sol]; ring

omit [IsStrictOrderedRing R] in
private theorem dist (x y z : K) : N (x-z) ≤ max (N (x-y)) (N (y-z)) := by
  calc
    N (x-z) = N (x-y+(y-z)) := by rw [sub_add_sub_cancel]
    _ ≤ _ := ultra _ _

omit ultra in
private theorem miss {ρ δ h x y a b : R} (pos : 0 < ρ) (lower : ρ < δ)
    (p : δ ≤ x) (q : δ ≤ y) (late : ρ < h) (tri : y ≤ max x h)
    (size : a*x^2 = δ*ρ) (sep : b*x*y = δ*h) : a < b := by
  have dp := pos.trans lower
  have xp := dp.trans_le p
  have yp := dp.trans_le q
  have lt : ρ*y < h*x := by
    refine (mul_le_mul_of_nonneg_left tri pos.le).trans_lt ?_
    rw [mul_max_of_nonneg _ _ pos.le]
    refine max_lt (mul_lt_mul_of_pos_right late xp) ?_
    rw [mul_comm ρ]
    exact mul_lt_mul_of_pos_left (lower.trans_le p) (pos.trans late)
  refine lt_of_mul_lt_mul_right ?_ (mul_pos (pow_pos xp 2) yp).le
  calc
    a*(x^2*y) = δ*(ρ*y) := by rw [← mul_assoc, size, mul_assoc]
    _ < δ*(h*x) := mul_lt_mul_of_pos_left lt dp
    _ = b*(x^2*y) := by rw [← mul_assoc, ← sep]; ring

/-- Here x and y are the two corner norms divided by their maximum,
δ the global minimum in the same units, and ρ the period threshold.
At a collision the norm of the corner is the same in both blocks. -/
theorem split {ρ δ h x y : R} {a b c d : K}
    (pos : 0 < ρ) (lower : ρ < δ) (p : δ ≤ x) (q : δ ≤ y)
    (xy : x ≤ max y h) (yx : y ≤ max x h)
    (left : N a*x^2 = δ*ρ) (right : N b*y^2 = δ*ρ)
    (sep : N (c-d)*x*y = δ*h) :
    (h ≤ ρ → x = y ∧ ∀ z, N (z-c) ≤ N a ↔ N (z-d) ≤ N b) ∧
    (ρ < h → ∀ z, N (z-c) ≤ N a → N (z-d) ≤ N b → False) := by
  constructor
  · intro close
    have same : x = y := by
      have low := close.trans lower.le
      exact (xy.trans (max_le le_rfl (low.trans q))).antisymm
        (yx.trans (max_le le_rfl (low.trans p)))
    subst y
    have dp := pos.trans lower
    have sq := pow_pos (dp.trans_le p) 2
    have radius := mul_right_cancel₀ sq.ne' (left.trans right.symm)
    have inside : N (c-d) ≤ N a := by
      refine le_of_mul_le_mul_right ?_ sq
      rw [left, pow_two, ← mul_assoc, sep]
      exact mul_le_mul_of_nonneg_left close dp.le
    refine ⟨rfl, fun z => ?_⟩
    rw [← radius]
    exact ⟨fun hit => (dist ultra z c d).trans (max_le hit inside),
      fun hit => (dist ultra z d c).trans (max_le hit (by rwa [N.map_sub]))⟩
  · intro late z hz hc
    have l := miss pos lower p q late yx left sep
    have r := miss pos lower q p late xy right (x := y) (y := x) (b := N (c-d))
      (by rw [mul_right_comm, sep])
    have close := (dist ultra c z d).trans (max_le_max (by rwa [N.map_sub] : N (c-z) ≤ N a) hc)
    exact (max_lt l r).not_ge close

end MatrixMortality.PrimeGap
