import MatrixMortality.ReturnTurn
import MatrixMortality.ReturnPrime

/-!
# The size of an as yet untested exponent

The real estimate uses the zeroth coefficient only. At the place
we will compare all coefficients up to degree nine, including the
one with this potentially very large exponent in it.
-/

namespace MatrixMortality.ReturnHinge

variable {q x y : ℚ} {s : Place q} {e b lo : ℤ} {g : Dial q} {n : ℕ}

private theorem decay {u : ℚ} (pos : 0 ≤ u) (k : ℕ) :
    u^k*(1+k*(1-u)) ≤ 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have small : u*(1+(↑(k+1):ℚ)*(1-u)) ≤ 1+k*(1-u) := by
      push_cast
      have h := mul_nonneg (show 0 ≤ (k:ℚ)+1 by positivity) (sq_nonneg (1-u))
      linarith only [h]
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left small (pow_nonneg pos _)).trans ih

/-- The comparison range is set after the real scale. -/
structure Credit (g : Dial q) (s : Place q) (N B : ℕ) : Prop where
  /-- Low coefficients of the perturbation. -/
  armed : g.Armed s
  /-- The perturbation cannot be too small. -/
  perturb : 4 ≤ N*(1+g.v)
  /-- Covers negative exponents as well. -/
  floor : 34 ≤ N
  /-- The prime permits all comparisons with window entries of size B. -/
  exact : Clear s (4*(N+B+10))

namespace Credit

variable {N B : ℕ}

theorem bound (c : Credit g s N B) (f : g.Fit s) (h : g.Front s n y)
    (floor : -34 ≤ e) (large : 1/2 ≤ |g.v^e*y|) : e.natAbs ≤ N := by
  rcases le_total 0 e with hx|hx
  · obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le hx
    have real := (h.trail.inside f.window).1.trans f.window.range.2
    have cap := mul_le_mul_of_nonneg_left real (pow_nonneg (abs_nonneg g.v) k)
    change 1/2 ≤ |g.v^(k:ℤ)*y| at large
    rw [zpow_natCast,abs_mul,abs_pow] at large
    have cost := decay (abs_nonneg g.v) k
    have gap : 0 < 1+g.v := by linarith [f.negative.1]
    have estimate : (k:ℚ)*(1+g.v) ≤ 4 := by
      by_contra! bad
      rw [show 1-|g.v|=1+g.v by rw [abs_of_neg f.vneg,sub_neg_eq_add]] at cost
      have pos : 1/4 ≤ |g.v|^k := by linarith only [large,cap]
      linarith only [cost,mul_le_mul_of_nonneg_right pos
        (show 0 ≤ 1+(k:ℚ)*(1+g.v) by linarith only [bad]),bad]
    have le := le_of_mul_le_mul_right (estimate.trans c.perturb) gap
    simpa using (show k ≤ N by exact_mod_cast le)
  · have hc := c.floor
    omega

end Credit
end MatrixMortality.ReturnHinge
