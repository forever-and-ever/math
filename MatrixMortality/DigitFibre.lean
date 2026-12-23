import MatrixMortality.DigitTrace

/-!
# At most two affine offsets from one occurrence

Moving powers of X to either side of a matrix P leaves the trace
of P⁻¹ X P X unchanged. For a fixed affine slope this invariant
is quadratic in the offset as soon as X moves infinity.
-/

namespace MatrixMortality.DigitFibre

open Matrix
open scoped Matrix

local notation "Plate" => CongruenceBlindOrbit.Square₂ ℚ

private def mark (X P : Plate) := (P.adjugate*X*P*X).trace

variable {X A P Y : Plate} {q s t u : ℚ}

private theorem left (h : Commute X A) :
    mark X (A*P) = A.det*mark X P := by
  have eq : A.adjugate*X*A = A.det • X := by
    rw [mul_assoc, h.eq, ← mul_assoc, adjugate_mul, smul_mul, one_mul]
  unfold mark
  rw [adjugate_mul_distrib, mul_assoc P.adjugate, mul_assoc P.adjugate,
    ← mul_assoc (A.adjugate*X), eq, smul_mul, Matrix.mul_smul, Matrix.smul_mul, trace_smul]
  simp only [mul_assoc, smul_eq_mul]

private theorem right (h : Commute X A) :
    mark X (P*A) = A.det*mark X P := by
  have eq : (P*A)*X = (P*X)*A := by rw [mul_assoc, ← h.eq, mul_assoc]
  unfold mark
  rw [adjugate_mul_distrib, mul_assoc _ (P*A), eq]
  rw [← mul_assoc, trace_mul_comm _ A]
  simp only [← mul_assoc]
  rw [mul_adjugate, smul_mul, one_mul, smul_mul, smul_mul, smul_mul, trace_smul]
  simp only [mul_assoc, smul_eq_mul]

private theorem invariant (X Y : Plate) (i j : ℕ) :
    Y.det*mark X (X^i*Y*X^j) = (X^i*Y*X^j).det*mark X Y := by
  rw [right ((Commute.refl X).pow_right j), left ((Commute.refl X).pow_right i),
    det_mul, det_mul]
  ring

/-- A digit with fixed slope, up to projective rescaling. -/
def One (X Y : Plate) (q t : ℚ) : Prop :=
  ∃ i j : ℕ, ∃ k : ℚ, k ≠ 0 ∧ X^i*Y*X^j = k • !![q,t; 0,1]

private def value (X : Plate) (q t : ℚ) : ℚ :=
  q*(X 0 0^2+X 1 1^2)+(1+q^2)*X 0 1*X 1 0+
    X 1 0*(1-q)*(X 0 0-X 1 1)*t-X 1 0^2*t^2

private theorem fixed (w : One X Y q t) :
    Y.det*value X q t = q*mark X Y := by
  obtain ⟨i,j,k,nz,eq⟩ := w
  have claim := invariant X Y i j
  rw [eq] at claim
  have form : mark X (k • !![q,t; 0,1]) = k^2 * value X q t := by
    simp only [mark, value, trace_fin_two, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    simp
    ring
  have size : (k • !![q,t; 0,1]).det = k^2*q := by simp [det_fin_two]; ring
  rw [form, size] at claim
  exact mul_left_cancel₀ (pow_ne_zero 2 nz) (by linear_combination claim)

private theorem roots (ny : Y.det ≠ 0) (nx : X 1 0 ≠ 0)
    (a : One X Y q s) (b : One X Y q t) (diff : s ≠ t) :
    (1-q)*(X 0 0-X 1 1) = X 1 0*(s+t) := by
  have same := sub_eq_zero.mpr ((fixed a).trans (fixed b).symm)
  unfold value at same
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ny nx) (sub_ne_zero.mpr diff))
    (by linear_combination same)

/-- If X moves infinity and Y is nonsingular, three equal-slope
affine products containing Y exactly once cannot all be distinct. -/
theorem two (ny : Y.det ≠ 0) (nx : X 1 0 ≠ 0)
    (a : One X Y q s) (b : One X Y q t) (c : One X Y q u) : s = t ∨ s = u ∨ t = u := by
  by_cases st : s = t
  · exact .inl st
  by_cases su : s = u
  · exact .inr (.inl su)
  have same := (roots ny nx a b st).symm.trans (roots ny nx a c su)
  exact .inr (.inr (add_left_cancel (mul_left_cancel₀ nx same)))

end MatrixMortality.DigitFibre
