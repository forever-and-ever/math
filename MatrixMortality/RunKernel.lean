import MatrixMortality.RunMeter

/-!
# A nonzero first column through consecutive singular reductions
-/

namespace MatrixMortality.RunBarrier

open Polynomial
open scoped Matrix Polynomial

noncomputable section

variable {M N D : Sheet} {h k l j : ℕ}

/-- A step either has unit determinant up to a monomial, or crosses
to the second lattice and back with a nonzero lower left residue. -/
def Stroke (D : Sheet) : Prop :=
  Meter D 0 ∨ (Meter D 1 ∧ (atOne D 1 0 : Ink) ≠ 0)

/-- The first column survives reduction at three. -/
def Upright (M : Sheet) : Prop := ∃ i, red M i 0 ≠ 0

theorem Meter.upright (a : Meter M 0) : Upright M := by
  by_contra! no
  apply a.unit
  have zero (i : Fin 2) : red M i 0 = 0 := by
    by_contra bad
    exact no ⟨i, bad⟩
  rw [Matrix.det_fin_two, zero 0, zero 1, zero_mul, mul_zero, sub_zero]

private theorem keeps_column {A B : Plate Ink[X]} (live : A ≠ 0) (safe : ∃ i, B i 0 ≠ 0)
    (eq : A * B.adjugate = 0) : ∃ i, A i 0 ≠ 0 := by
  by_contra! no
  apply live
  refine Matrix.ext fun i j => ?_
  fin_cases j
  · exact no i
  · obtain ⟨k,hk⟩ := safe
    have row (j : Fin 2) : (A * B.adjugate) i j = 0 := by rw [eq]; rfl
    fin_cases k
    · have h1 := row 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two,
        no, zero_mul,
        zero_add] at h1
      exact (mul_eq_zero.mp h1).resolve_right hk
    · have h0 := row 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two,
        no, zero_mul,
        zero_add] at h0
      exact (mul_eq_zero.mp h0).resolve_right (neg_ne_zero.mpr hk)

private theorem shadow_adj (M : Sheet) : red M.adjugate = (red M).adjugate := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, red_cell]

/-- Away from the base lattice the two reduced products share a kernel.
The determinant brings twice the old height; the new cancellation
can take away at most the old height. -/
theorem Meter.propagate (old : Meter M h) (pos : 0 < h) (safe : Upright M)
    (eq : D * M = ((3 : ℤ[X]) ^ j) • N) (le : j ≤ h) (live : red N ≠ 0) : Upright N := by
  obtain ⟨d,i,_,vol⟩ := old.volume
  have raw : ((3 : ℤ[X]) ^ j) • (N * M.adjugate) = M.det • D := by
    rw [← Matrix.smul_mul, ← eq, Matrix.mul_assoc, Matrix.mul_adjugate,
      Matrix.mul_smul, Matrix.mul_one]
  obtain ⟨u,r⟩ : ∃ u : ℕ, h+h = j+(u+1) := ⟨h+h-j-1, by omega⟩
  rw [vol, sq, ← pow_add, r, pow_add, mul_assoc, ← smul_smul] at raw
  have cut := cancel_scale (pow_ne_zero j (by norm_num : (3 : ℤ[X]) ≠ 0)) raw
  refine keeps_column live safe ?_
  rw [← shadow_adj, ← map_mul, cut, red_scalar, map_mul, map_pow, tint_three, zero_pow
    (Nat.succ_ne_zero _), zero_mul, zero_smul]

end

end MatrixMortality.RunBarrier
