import MatrixMortality.UnrestrictedQuarter

/-!
# Positive approximations with the exact determinant

Products and arbitrary nonzero scalars preserve the ability to
imitate integral matrices. Division spends extra precision, not
a coprimality hypothesis.
-/

namespace MatrixMortality.Cusp

open scoped Matrix
open PrimitiveResidue

variable {ι : Type*} {X : ι → Letter} {A B C D : Letter} {m k : ℤ}

/-- A positive spelling, with separate scales for the two representatives. -/
def Spells (X : ι → Letter) (A : Letter) : Prop :=
  ∃ w : List ι, ∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ a • wordProduct X w = b • A

/-- Entrywise congruence at an integer level. -/
def Fits (m : ℤ) (A B : Letter) : Prop := ∀ i j, A i j ≡ B i j [ZMOD m]

/-- Congruent *integral* matrices of the same determinant at every
nonzero modulus, obtained from positive words by rescaling. -/
def Shadow (X : ι → Letter) (A : Letter) : Prop :=
  ∀ m : ℤ, m ≠ 0 → ∃ B : Letter, B.det = A.det ∧ Fits m B A ∧ Spells X B

theorem Spells.word (X : ι → Letter) (w : List ι) : Spells X (wordProduct X w) :=
  ⟨w, 1, 1, one_ne_zero, one_ne_zero, rfl⟩

theorem Spells.one (X : ι → Letter) : Spells X 1 := by simpa using Spells.word X []

theorem Spells.mul (x : Spells X A) (y : Spells X B) : Spells X (A*B) := by
  obtain ⟨u, a, b, an, bn, left⟩ := x
  obtain ⟨v, c, d, cn, dn, right⟩ := y
  refine ⟨u++v, a*c, b*d, mul_ne_zero an cn, mul_ne_zero bn dn, ?_⟩
  rw [wordProduct_append]
  rw [mul_comm a c, mul_comm b d]
  have eq := congrArg₂ (· * ·) left right
  simpa only [Matrix.smul_mul, Matrix.mul_smul, smul_smul] using eq

theorem Spells.pow (x : Spells X A) (n : ℕ) : Spells X (A^n) := by
  induction n with
  | zero => simpa using Spells.one X
  | succ n ih => rw [pow_succ]; exact ih.mul x

theorem Spells.drop (x : Spells X (k • A)) (nz : k ≠ 0) : Spells X A := by
  obtain ⟨w, a, b, an, bn, eq⟩ := x
  exact ⟨w, a, b*k, an, mul_ne_zero bn nz, by simpa only [smul_smul] using eq⟩

theorem Spells.shadow (x : Spells X A) : Shadow X A :=
  fun _ _ => ⟨A, rfl, fun _ _ => Int.ModEq.refl _, x⟩

theorem Fits.mul (x : Fits m A B) (y : Fits m C D) : Fits m (A*C) (B*D) := by
  intro i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  exact ((x i 0).mul (y 0 j)).add ((x i 1).mul (y 1 j))

theorem Shadow.scale (x : Shadow X A) (nz : k ≠ 0) : Shadow X (k • A) := by
  intro m mn
  obtain ⟨B, det, same, word⟩ := x m mn
  refine ⟨k • B, by rw [Matrix.det_smul, det, Matrix.det_smul], ?_, ?_⟩
  · exact fun i j => (same i j).mul_left k
  · obtain ⟨u, a, b, an, bn, eq⟩ := word
    exact ⟨u, a*k, b, mul_ne_zero an nz, bn, by
      rw [mul_comm a, ← smul_smul, eq, smul_comm k b]⟩

theorem Shadow.mul (x : Shadow X A) (y : Shadow X B) : Shadow X (A*B) := by
  intro m nz
  obtain ⟨C, dc, ca, wc⟩ := x m nz
  obtain ⟨D, dd, db, wd⟩ := y m nz
  exact ⟨C*D, by rw [Matrix.det_mul, dc, dd, Matrix.det_mul], ca.mul db, wc.mul wd⟩

/-- Spend extra precision before dividing out an integer scalar. -/
theorem Shadow.drop (x : Shadow X (k • A)) (nz : k ≠ 0) : Shadow X A := by
  intro m mn
  obtain ⟨B, det, same, word⟩ := x (k*m) (mul_ne_zero nz mn)
  choose f hf using fun i j => Int.modEq_iff_add_fac.mp (same i j).symm
  let C : Letter := Matrix.of fun i j => A i j + m*f i j
  have scaled : B = k • C := by
    ext i j
    rw [hf]
    simp only [Matrix.smul_apply, smul_eq_mul, C, Matrix.of_apply]
    ring
  have cancel := congrArg Matrix.det scaled
  have equal : k^2*C.det = k^2*A.det := by
    simpa only [Matrix.det_smul, Fintype.card_fin] using cancel.symm.trans det
  refine ⟨C, mul_left_cancel₀ (pow_ne_zero 2 nz) equal, ?_, Spells.drop (scaled ▸ word) nz⟩
  exact fun i j => (Int.modEq_iff_add_fac.mpr ⟨f i j, rfl⟩).symm

end MatrixMortality.Cusp
