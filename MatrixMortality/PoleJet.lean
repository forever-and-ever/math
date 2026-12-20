import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring

/-!
# A long run at an extreme Laurent degree

Strip off the monomial and the leading scalar at a pole. If the
remaining unit starts with 1 + c X^m, the n-th difference of the
jets sampled every r steps has coefficient (rc)^n times the
initial leading coefficient at degree mn.
-/

namespace MatrixMortality.PoleJet

open PowerSeries

variable {K : Type*} [NormedField K] {u v : K⟦X⟧} {m : ℕ}

private theorem stride (hm : 0 < m) (hu : u - 1 = X^m * v) (r : ℕ) :
    ∃ w : K⟦X⟧, u^r - 1 = X^m * w ∧ constantCoeff w = r * constantCoeff v := by
  induction r with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ r ih =>
    obtain ⟨w, hw, hw₀⟩ := ih
    have h₀ : constantCoeff u = 1 := by
      have h := congrArg constantCoeff hu
      simpa [zero_pow hm.ne', sub_eq_zero] using h
    refine ⟨w*u+v, ?_, ?_⟩
    · rw [mul_add, ← mul_assoc, ← hw, ← hu, pow_succ]
      ring
    · rw [map_add, map_mul, hw₀, h₀, Nat.cast_succ]
      ring

private theorem difference (q z : K⟦X⟧) (n k : ℕ) {B : ℝ}
    (bound : ∀ i ≤ n, ‖coeff k (q^i*z)‖ ≤ B) :
    ‖coeff k ((q-1)^n*z)‖ ≤ 2^n*B := by
  induction n generalizing z with
  | zero => simpa using bound 0 le_rfl
  | succ n ih =>
    have next : ∀ i ≤ n, ‖coeff k (q^i*(q*z))‖ ≤ B := by
      intro i hi
      rw [← mul_assoc, ← pow_succ]
      exact bound (i+1) (Nat.succ_le_succ hi)
    have split : (q-1)^(n+1)*z = (q-1)^n*(q*z) - (q-1)^n*z := by ring
    rw [split, map_sub]
    calc
      _ ≤ _ := norm_sub_le _ _
      _ ≤ 2^n*B + 2^n*B :=
        add_le_add (ih (q*z) next) (ih z fun i hi => bound i (Nat.le_succ_of_le hi))
      _ = _ := by ring

/-- The bound is needed at only one coefficient of each sampled jet. -/
theorem growth (hm : 0 < m) (hu : u - 1 = X^m * v) (z : K⟦X⟧) (r n : ℕ) {B : ℝ}
    (bound : ∀ i ≤ n, ‖coeff (m*n) (u^(r*i)*z)‖ ≤ B) :
    ‖(r : K) * constantCoeff v‖^n * ‖constantCoeff z‖ ≤ 2^n*B := by
  obtain ⟨w, hw, lead⟩ := stride hm hu r
  have estimate := difference (u^r) z n (m*n) (B := B)
    (fun i hi => by rw [← pow_mul]; exact bound i hi)
  have read : coeff (m*n) ((u^r-1)^n*z) = (r * constantCoeff v)^n * constantCoeff z := by
    rw [hw, mul_pow, ← pow_mul, mul_assoc, coeff_X_pow_mul', if_pos le_rfl,
      Nat.sub_self, coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, lead]
  rwa [read, norm_mul, norm_pow] at estimate

end MatrixMortality.PoleJet
