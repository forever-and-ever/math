import MatrixMortality.RunReduction

/-!
# The width of a product and the shape of a monomial divisor
-/

namespace MatrixMortality.RunBarrier

open Polynomial
open scoped Matrix Polynomial

noncomputable section

section

variable {R : Type} [CommRing R] [IsDomain R] {f g : R[X]} {c : R}

/-- Difference between largest and smallest supported exponent, or zero at zero. -/
def width (f : R[X]) : ℕ := f.natDegree - f.natTrailingDegree

theorem width_mul (a : f ≠ 0) (b : g ≠ 0) : width (f*g) = width f + width g := by
  have hf := natTrailingDegree_le_natDegree f
  have hg := natTrailingDegree_le_natDegree g
  unfold width
  rw [natDegree_mul a b, natTrailingDegree_mul a b]
  omega

theorem width_single (hc : c ≠ 0) (n : ℕ) : width (C c * X ^ n) = 0 := by
  rw [width_mul (C_ne_zero.mpr hc) (pow_ne_zero n X_ne_zero)]
  simp [width, natTrailingDegree_C, natTrailingDegree_X_pow]

theorem single_factor {n : ℕ} (hc : c ≠ 0) (eq : f*g = C c * X ^ n) :
    ∃ k : ℕ, f = C (eval 1 f) * X ^ k := by
  have nz : f*g ≠ 0 := eq.symm ▸ mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero n X_ne_zero)
  obtain ⟨hf,hg⟩ := mul_ne_zero_iff.mp nz
  have vanish := width_mul hf hg
  rw [eq, width_single hc] at vanish
  have zero : f.natDegree ≤ f.natTrailingDegree :=
    Nat.sub_eq_zero_iff_le.mp (by unfold width at vanish; omega)
  have single : f = C (f.coeff f.natDegree) * X ^ f.natDegree := by
    ext k
    rw [coeff_C_mul_X_pow]
    split
    next e => rw [e]
    next e =>
      rcases Nat.lt_or_gt_of_ne e with lt|gt
      · exact coeff_eq_zero_of_lt_natTrailingDegree (lt.trans_le zero)
      · exact coeff_eq_zero_of_natDegree_lt gt
  have lead := congrArg (eval 1) single
  rw [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one] at lead
  exact ⟨f.natDegree, by rw [lead]; exact single⟩
end

/-- The common polynomial factor retained by a register after reduction. -/
def scar (n : ℕ) : Ink[X] := X^n - 1

theorem scar_width {n : ℕ} (pos : 0 < n) : scar n ≠ 0 ∧ width (scar n) = n := by
  have cc : constantCoeff (scar n) ≠ 0 := by
    simp [scar, pos.ne]
  have nz : scar n ≠ 0 := fun z => cc (by rw [z, map_zero])
  refine ⟨nz, ?_⟩
  rw [width, natTrailingDegree_eq_zero_of_constantCoeff_ne_zero cc, Nat.sub_zero, scar,
    ← map_one (C : Ink →+* Ink[X]), natDegree_X_pow_sub_C]

theorem compare_scars {a b : ℕ} {f g : Ink[X]} (pos : 0 < a) (nf : f ≠ 0)
    (wg : width g = 0) (wf : width f = 0) (eq : f * scar a = g * scar b) : a = b := by
  obtain ⟨na,la⟩ := scar_width pos
  have nz := mul_ne_zero nf na
  rw [eq] at nz
  obtain ⟨ng,nb⟩ := mul_ne_zero_iff.mp nz
  have bp : 0 < b := Nat.pos_of_ne_zero fun e => nb (by simp [e, scar])
  have same := congrArg width eq
  rw [width_mul nf na, width_mul ng nb, wf, wg, la, (scar_width bp).2] at same
  simpa only [zero_add] using same

end

end MatrixMortality.RunBarrier
