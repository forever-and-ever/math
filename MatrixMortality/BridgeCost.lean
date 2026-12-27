import Mathlib.Data.Int.GCD
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A weighted content for a dilation and shifted reciprocal

At a denominator prime of odd order the natural scale involves a half
power. Keeping the square makes the estimate an integral divisibility.
The archimedean weights differ in the two directions.
-/

namespace MatrixMortality.BridgeCost

/-- Square of the content in the two unequal coordinate scales. -/
def weight (d a b : ℤ) : ℕ := Int.gcd (d*a^2) (b^2)

variable {d a b : ℤ}

private theorem translate (d a b : ℤ) : weight d a b ∣ weight d (a+b) b := by
  have left : (weight d a b : ℤ) ∣ d*a^2 := Int.gcd_dvd_left _ _
  have right : (weight d a b : ℤ) ∣ b^2 := Int.gcd_dvd_right _ _
  refine Int.dvd_gcd ?_ right
  have mixed : (weight d a b : ℤ) ∣ d*(a*b) := by
    rw [← Int.pow_dvd_pow_iff (n := 2) (by decide), mul_pow, mul_pow, pow_two d,
      mul_mul_mul_comm, pow_two]
    exact mul_dvd_mul left (dvd_mul_of_dvd_right right _)
  rw [add_sq, mul_add, mul_add, mul_assoc, mul_left_comm d 2]
  exact dvd_add (dvd_add left (dvd_mul_of_dvd_right mixed _)) (dvd_mul_of_dvd_right right _)

theorem shift (d a b : ℤ) : weight d (a+b) b = weight d a b := by
  have back := translate d (a+b) (-b)
  have neg (x : ℤ) : weight d x (-b) = weight d x b := by simp [weight]
  rw [neg, neg, add_neg_cancel_right] at back
  exact Nat.dvd_antisymm back (translate d a b)

theorem diagonal (d a b r s : ℤ) :
    weight d (r*a) (s*b) ∣ (r*s).natAbs^2 * weight d a b := by
  have scale := Int.gcd_mul_left ((r*s)^2) (d*a^2) (b^2)
  rw [Int.natAbs_pow] at scale
  rw [weight, weight, ← scale]
  refine Int.dvd_gcd ?_ ?_
  · rw [show (r*s)^2 * (d*a^2) = s^2 * (d*(r*a)^2) by ring]
    exact dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _
  · rw [show (r*s)^2 * b^2 = r^2 * (s*b)^2 by ring]
    exact dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _

private theorem cross (d a b n : ℤ) :
    weight d (n*b) (d*a) ∣ d.natAbs*n.natAbs^2 * weight d a b := by
  have scale := Int.gcd_mul_left (d*n^2) (d*a^2) (b^2)
  rw [Int.natAbs_mul, Int.natAbs_pow] at scale
  rw [weight, weight, ← scale]
  refine Int.dvd_gcd ?_ ?_
  · rw [show d*n^2 * (d*a^2) = n^2 * (d*a)^2 by ring]
    exact dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _
  · rw [show d*n^2 * b^2 = d*(n*b)^2 by ring]
    exact Int.gcd_dvd_left _ _

/-- The numerator and denominator of the reciprocal pay different powers. -/
theorem reciprocal (d a b n : ℤ) :
    weight d (n*b) (d*(a+b)) ∣ d.natAbs*n.natAbs^2 * weight d a b ∧
    weight d (n*b-d*a) (d*a) ∣ d.natAbs*n.natAbs^2 * weight d a b := by
  have forward := cross d (a+b) b n
  rw [shift] at forward
  have back := shift d (n*b-d*a) (d*a)
  rw [sub_add_cancel] at back
  exact ⟨forward, back ▸ cross d a b n⟩

/-- At cost r, a single quadratic inequality suffices on all signed inputs. -/
theorem real_cost (n d r a b : ℝ) (hn : 0 ≤ n) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (cost : r*(r+d) ≤ d*n) :
    r * (d*|a| + r*|b|) ≤ d*|n*b| + r*|d*(a+b)| ∧
    r * (d*|a| + (d+r)*|b|) ≤ d*|n*b-d*a| + (d+r)*|d*a| := by
  have gap := mul_le_mul_of_nonneg_right cost (abs_nonneg b)
  constructor
  · rw [abs_mul, abs_of_nonneg hn, abs_mul, abs_of_nonneg hd]
    have tri : |a| - |b| ≤ |a+b| := by
      simpa using abs_sub_abs_le_abs_sub a (-b)
    linear_combination gap + r*d * tri
  · have tri := abs_sub_abs_le_abs_sub (n*b) (d*a)
    rw [abs_mul, abs_of_nonneg hn, abs_mul, abs_of_nonneg hd] at tri
    rw [abs_mul, abs_of_nonneg hd]
    linear_combination gap + d * tri

end MatrixMortality.BridgeCost
