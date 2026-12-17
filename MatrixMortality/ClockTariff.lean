import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.LinearCombination

/-!
# Two forced ratios of exponents

The variables count independently repeated blocks. Coefficients detect a
compulsory coincidence of two positions. First moments at one recover
the remaining ratio without any bound on the lengths.
-/

namespace MatrixMortality.ClockTariff

open Polynomial

local notation "p" => (X : ℤ[X])

private theorem match_two {a b c d : ℕ} (h : p^a+p^b = p^c+p^d) :
    a = c ∧ b = d ∨ a = d ∧ b = c := by
  have atA := congrArg (fun f : ℤ[X] => f.coeff a) h
  simp only [coeff_add, coeff_X_pow] at atA
  have land : a = c ∨ a = d := by split_ifs at atA <;> omega
  have unique {i j : ℕ} (e : p^i = p^j) : i = j := by
    simpa using congrArg natDegree e
  rcases land with eq | eq
  · subst c
    exact .inl ⟨rfl, unique (add_left_cancel h)⟩
  · subst d
    rw [add_comm _ (p^a)] at h
    exact .inr ⟨rfl, unique (add_left_cancel h)⟩

/-- The exponents in the two-to-three comparison include a
register input n and output k+l. -/
theorem two {k l s u v n : ℕ} (hk : 0 < k) (hl : 0 < l) (hv : 0 < v) (hn : 0 < n)
    (front : p^l + p^(k+l) + p^(s+v) = p^k + p^s + p^(s+n))
    (back : p^n - p^v + p^k - p^(k+l) = p^(u+v) + p^(u+v) - p^u - p^(u+n)) :
    n = 2*l ∧ k = 2*l := by
  have moment := congrArg (fun f : ℤ[X] => eval 1 (derivative f)) back
  simp only [map_add, map_sub, derivative_X_pow, eval_add, eval_sub, eval_mul, eval_C,
    eval_pow, eval_X, one_pow, mul_one] at moment
  by_cases same : k = l
  · subst k
    have pair : p^(l+l) + p^(s+v) = p^s + p^(s+n) := by linear_combination front
    have eq : v = n := by
      have h := match_two pair
      omega
    subst v
    have bad : p^l + p^u = p^(l+l) + p^(u+n) := by linear_combination back
    have h := match_two bad
    omega
  · have hit := congrArg (fun f : ℤ[X] => f.coeff k) front
    simp (disch := omega) only [coeff_add, coeff_X_pow, if_neg] at hit
    have land : s+v = k := by split_ifs at hit <;> omega
    rw [land] at front
    have pair : p^l + p^(k+l) = p^s + p^(s+n) := by linear_combination front
    have h := match_two pair
    omega

/-- At the second comparison the highest position appears on both
sides only if the two final delays sum to the whole output k+r+l. -/
theorem three {k r l t u v n : ℕ} (hk : 0 < k) (hr : 0 < r) (hl : 0 < l) (ht : 0 < t)
    (front : p^k + p^r + p^(r+l) + p^(t+k+r) + p^(t+k+r+l) =
      p^(k+r) + p^(k+r+l) + p^t + p^(t+k) + p^(t+u+v))
    (back : p^n + p^k + p^(u+v) = p^(k+r) + p^(k+r+l) + p^v) :
    n = 3*k ∧ r = 2*k ∧ l = k := by
  have peak := congrArg (fun f : ℤ[X] => f.coeff (t+k+r+l)) front
  simp (disch := omega) only [coeff_add, coeff_X_pow, if_neg] at peak
  have mass : u+v = k+r+l := by split_ifs at peak <;> omega
  rw [mass] at back
  have last : p^n + p^k = p^(k+r) + p^v := by linear_combination back
  have tail := match_two last
  rw [show t+u+v = t+k+r+l by omega] at front
  have core := add_right_cancel front
  have moment := congrArg (fun f : ℤ[X] => eval 1 (derivative f)) core
  simp only [map_add, derivative_X_pow, eval_add, eval_mul, eval_C, eval_pow,
    eval_X, one_pow, mul_one] at moment
  have start := congrArg (fun f : ℤ[X] => f.coeff k) core
  simp (disch := omega) only [coeff_add, coeff_X_pow, if_neg] at start
  have lead : k = t := by split_ifs at start <;> omega
  subst t
  rw [show k+k = r by omega] at core
  have pair : p^(r+l) + p^(r+r) = p^(k+r) + p^(k+r+l) := by linear_combination core
  have h := match_two pair
  omega

end MatrixMortality.ClockTariff
