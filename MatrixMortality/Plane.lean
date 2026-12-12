import MatrixMortality.MatrixSemigroup
import Mathlib.Tactic

/-! # Projective plane actions and triangular data matrices -/

namespace MatrixMortality
open scoped Matrix

/-- Matrices acting on the plane of a zero wait. -/
abbrev Plane := Square (Fin 2) ℚ

/-- A product in the indicated family realizes A up to a nonzero rational scale. -/
def Plays {α : Type*} (f : α → Plane) (A : Plane) : Prop :=
  ∃ (w : List α) (d : ℚ), d ≠ 0 ∧ wordProduct f w = d • A

namespace Plays

variable {α : Type*} {f : α → Plane} {A B : Plane}

theorem letter (a : α) : Plays f (f a) := ⟨[a], 1, one_ne_zero, by simp⟩

theorem mul (ha : Plays f A) (hb : Plays f B) : Plays f (A * B) := by
  obtain ⟨w, d, hd, hw⟩ := ha
  obtain ⟨v, e, he, hv⟩ := hb
  refine ⟨w ++ v, d*e, mul_ne_zero hd he, ?_⟩
  rw [wordProduct_append, hw, hv, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem pow (ha : Plays f A) (n : ℕ) : Plays f (A ^ n) := by
  induction n with
  | zero => exact ⟨[], 1, one_ne_zero, by simp⟩
  | succ n ih => rw [pow_succ]; exact ih.mul ha

theorem cancel {r : ℚ} (ha : Plays f (r • A)) (hr : r ≠ 0) : Plays f A := by
  obtain ⟨w, d, hd, hw⟩ := ha
  exact ⟨w, d*r, mul_ne_zero hd hr, by rw [hw, smul_smul]⟩

theorem mortal (h : Plays f 0) : IsMortal f := by
  obtain ⟨w, _, _, hw⟩ := h
  have zero : wordProduct f w = 0 := by simpa using hw
  exact ⟨w, fun nil => one_ne_zero (by simpa only [nil, wordProduct_nil] using zero), zero⟩

end Plays

/-- Inverse of the triangular matrix with top row (1,a,−H) and places t,σ. -/
def backward (a H t σ : ℚ) : Square (Fin 3) ℚ :=
  !![1, -a/t, H/σ; 0, 1/t, 0; 0, 0, 1/σ]

theorem backward_mul (a H b K t σ u τ : ℚ)
    (ht : t ≠ 0) (hs : σ ≠ 0) (hu : u ≠ 0) (hr : τ ≠ 0) :
    backward a H t σ * backward b K u τ =
      backward (a+t*b) (H+σ*K) (t*u) (σ*τ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [backward, Matrix.mul_apply, Fin.sum_univ_succ] <;> field_simp
  ring

end MatrixMortality
