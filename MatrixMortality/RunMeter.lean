import MatrixMortality.RunReduction

/-!
# Heights at the two neighbouring lattices
-/

namespace MatrixMortality.RunBarrier

open Polynomial
open scoped Matrix Polynomial

noncomputable section

/-- First coordinate divisible by three. -/
def lattice : Plate ℤ := !![3, 0; 0, 1]

/-- After removing a common power at the first lattice, the second
lattice still sees the full factor recorded by the height. -/
structure Meter (M : Sheet) (h : ℕ) : Prop where
  volume : ∃ (d : ℤ) (l : ℕ), (d : Ink) ≠ 0 ∧
    M.det = ((3 : ℤ[X]) ^ h) ^ 2 * (C d * X ^ l)
  frame : ∃ K : Plate ℤ, atOne M * lattice = ((3 : ℤ) ^ h) • (lattice * K)

variable {M N : Sheet} {h k : ℕ}

theorem Meter.start : Meter 1 0 := by
  refine ⟨⟨1, 0, by simp, by simp⟩, 1, ?_⟩
  simp

theorem Meter.mul (a : Meter M h) (b : Meter N k) : Meter (M * N) (h+k) := by
  obtain ⟨d, i, hd, ma⟩ := a.volume
  obtain ⟨e, j, he, mb⟩ := b.volume
  obtain ⟨U, hu⟩ := a.frame
  obtain ⟨V, hv⟩ := b.frame
  refine ⟨⟨d*e, i+j, by simpa only [Int.cast_mul] using mul_ne_zero hd he, ?_⟩, U*V, ?_⟩
  · rw [Matrix.det_mul, ma, mb, pow_add, pow_add, map_mul]
    ring
  · rw [map_mul, Matrix.mul_assoc, hv, Matrix.mul_smul, ← Matrix.mul_assoc, hu,
      Matrix.smul_mul, Matrix.mul_assoc, smul_smul, mul_comm, ← pow_add]

theorem Meter.peel (a : Meter ((3 : ℤ[X]) • M) (h+1)) : Meter M h := by
  obtain ⟨d, i, hd, ma⟩ := a.volume
  obtain ⟨U, hu⟩ := a.frame
  refine ⟨⟨d, i, hd, ?_⟩, U, ?_⟩
  · rw [Matrix.det_smul, Fintype.card_fin, pow_succ _ h] at ma
    refine mul_left_cancel₀ (by norm_num : (3 : ℤ[X]) ^ 2 ≠ 0) ?_
    rw [ma]
    ring
  · have single : atOne ((3 : ℤ[X]) • M) = (3 : ℤ) • atOne M := by
      simpa using eval_scalar 1 M
    rw [single, Matrix.smul_mul, pow_succ', ← smul_smul] at hu
    exact cancel_scale (by decide : (3 : ℤ) ≠ 0) hu

theorem Meter.unit (a : Meter M 0) : (red M).det ≠ 0 := by
  obtain ⟨d,i,hd,ma⟩ := a.volume
  rw [red_det, ma]
  rw [pow_zero, one_pow, one_mul, map_mul, tint_const, map_pow, tint_X]
  exact mul_ne_zero (C_ne_zero.mpr hd) (pow_ne_zero _ X_ne_zero)

theorem Meter.nonzero (a : Meter M 0) : red M ≠ 0 := by
  intro eq
  exact a.unit (by rw [eq, Matrix.det_zero])

theorem Meter.primitive (a : Meter M h) :
    ∃ (j g : ℕ) (N : Sheet), j+g = h ∧ M = ((3 : ℤ[X]) ^ j) • N ∧
      Meter N g ∧ red N ≠ 0 := by
  induction h generalizing M with
  | zero => exact ⟨0, 0, M, rfl, by simp, a, a.nonzero⟩
  | succ h ih =>
    by_cases eq : red M = 0
    · obtain ⟨P,rfl⟩ := split_three eq
      obtain ⟨j,g,N,add,scale,cert,live⟩ := ih a.peel
      exact ⟨j+1,g,N,by omega,by rw [scale, pow_succ', smul_smul],cert,live⟩
    · exact ⟨0,h+1,M,by simp,by simp,a,eq⟩

end

end MatrixMortality.RunBarrier
