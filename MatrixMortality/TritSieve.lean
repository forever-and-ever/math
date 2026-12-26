import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The cost of a tree of rational cylinders

Measure a cylinder by its real diameter divided by the grid
spacing forced by its trits. At a fork, the scale may split into
many different multiples. A budget dominates a fractional power
of the scale, and the children share at most half of it.
-/

namespace MatrixMortality.TritSieve

/-- An integer determinant cannot be nonzero if the shared residue
costs more than the real separation allows. -/
theorem isolate {a b c d e n : ℤ} {width : ℚ}
    (hb : 0 < b) (hd : 0 < d) (he : 0 < e)
    (shared : n ∣ a*d-c*b)
    (close : |(a:ℚ)/(e*b)-(c:ℚ)/(e*d)| ≤ width)
    (narrow : width * e * b * d < n) : a*d = c*b := by
  have h : |((a*d-c*b:ℤ):ℚ)| < n := by
    have identity : ((a*d-c*b:ℤ):ℚ) =
        ((a:ℚ)/(e*b)-(c:ℚ)/(e*d)) * e * b * d := by
      push_cast
      field_simp
    rw [identity, abs_mul, abs_mul, abs_mul, abs_of_pos (show (0:ℚ) < e by positivity),
      abs_of_pos (show (0:ℚ) < b by positivity), abs_of_pos (show (0:ℚ) < d by positivity)]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right close (by positivity)) (by positivity)) (by positivity)) narrow
  have small : |a*d-c*b| < n := by exact_mod_cast h
  by_contra ne
  have large := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr ne)) ((dvd_abs _ _).mpr shared)
  exact (not_le.mpr small) large

/-- The rational budget condition survives a scaled edge. -/
theorem edge {p d : ℕ} {x r z w : ℚ} (hr : 0 ≤ r) (hz : 0 ≤ z)
    (parent : x^p ≤ z^d) (price : r^p ≤ w^d) : (x*r)^p ≤ (z*w)^d := by
  rw [mul_pow, mul_pow]
  exact mul_le_mul parent price (pow_nonneg hr _) (pow_nonneg hz _)

/-- A closed node isolates a grid point. -/
theorem narrow {p d : ℕ} {x z : ℚ} (credit : x^p ≤ z^d) (hz : 0 ≤ z) (stop : z < 1)
    (hd : d ≠ 0) : x < 1 := by
  by_contra! openNode
  have small := pow_lt_one₀ hz stop hd
  exact (not_lt.mpr (one_le_pow₀ openNode)) (credit.trans_lt small)

/-- A finite search with budget z and n internal vertices. -/
inductive Sieve : ℚ → ℕ → Prop where
  | stop {z : ℚ} : z < 1 → Sieve z 0
  | split {z : ℚ} {m : ℕ} {weight : Fin m → ℚ} {nodes : Fin m → ℕ}
      (openNode : 1 ≤ z) (mass : ∑ i, weight i ≤ 1/2)
      (positive : ∀ i, 0 ≤ weight i)
      (children : ∀ i, Sieve (z * weight i) (nodes i)) :
      Sieve z (1 + ∑ i, nodes i)

/-- The number of splits is at most twice the root budget, at any arity. -/
theorem cost {z : ℚ} {n : ℕ} (tree : Sieve z n) (hz : 0 ≤ z) :
    (n:ℚ) ≤ 2*z := by
  induction tree with
  | stop =>
    rw [Nat.cast_zero]
    positivity
  | @split z m weight nodes live mass positive _ ih =>
    have total : (∑ i, (nodes i:ℚ)) ≤ 2*z*(∑ i, weight i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        (ih i (mul_nonneg hz (positive i))).trans_eq (mul_assoc 2 z (weight i)).symm
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sum]
    have paid := total.trans (mul_le_mul_of_nonneg_left mass (show 0 ≤ 2*z by positivity))
    linarith only [paid, live]

/-- One set of shares works for every reduced q ≥ 22. -/
theorem shares :
    (1/22 : ℚ)^12 ≤ (228/1000 : ℚ)^25 ∧
    (2/22 : ℚ)^12 ≤ (317/1000 : ℚ)^25 ∧
    (4/22 : ℚ)^12 ≤ (442/1000 : ℚ)^25 ∧
    ((228+317+442)/1000 : ℚ)^120 < 1/2 := by
  norm_num

end MatrixMortality.TritSieve
