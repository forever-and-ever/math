import MatrixMortality.CuspReturn

/-!
# From compact returns to every unimodular residue

The conjugation uses a word sending infinity to zero whose
determinant is the square of its lower-left coefficient. This is
what yields a lower shear of step one.
-/

namespace MatrixMortality.Cusp

open scoped Matrix
open PrimitiveResidue ModularGroup

variable {ι : Type*} {X : ι → Letter} {n m : ℤ} {A B : Letter} {v : Column}

/-- The reciprocal at determinant n. -/
def turn (n : ℤ) : Letter := !![0, -1; n, 1]

private theorem shear (n : ℤ) :
    let R := (T : Letter) * turn n * turn n
    (T : Letter)*(R*(T : Letter)*R.adjugate)*(T : Letter) = (-n^2) • (S : Letter) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [turn, coe_T, coe_S, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    <;> ring

theorem modular (nz : ∀ i, (X i).det ≠ 0) (returns : Returns X)
    (pos : Spells X (T : Letter))
    (nn : n ≠ 0) (letter : Spells X (turn n)) (unimodular : A.det = 1) :
    Shadow X A := by
  have wrap := (pos.mul letter).mul letter
  have undo := rewind nz returns wrap
  have core := (wrap.mul pos).shadow.mul undo
  have spin : Shadow X (S : Letter) := by
    have before := (pos.shadow.mul core).mul pos.shadow
    exact Shadow.drop (shear n ▸ before) (neg_ne_zero.mpr (pow_ne_zero 2 nn))
  have full (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Shadow X (g : Letter) := by
    induction g using (FixedDetMatrices.induction_on one_ne_zero) with
    | h0 B c x _ b =>
      rw [FixedDetMatrices.reps_one_id B c x b]
      exact (Spells.one X).shadow
    | hS B ih => exact spin.mul ih
    | hT B ih => exact pos.shadow.mul ih
  exact full ⟨A, unimodular⟩

theorem Fits.adj (same : Fits m A B) : Fits m A.adjugate B.adjugate := by
  intro i j
  rw [Matrix.adjugate_fin_two, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j
  · exact same 1 1
  · exact (same 0 1).neg
  · exact (same 1 0).neg
  · exact same 0 0

theorem Fits.act (same : Fits m A B) (v : Column) (i : Fin 2) :
    (A *ᵥ v) i ≡ (B *ᵥ v) i [ZMOD m] := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ((same i 0).mul_right _).add ((same i 1).mul_right _)

theorem unimodularImage (prim : Primitive v) (det : A.det = 1) : Primitive (A *ᵥ v) := by
  have divides := (content_dvd_det prim A).trans (dvd_of_eq det)
  exact Nat.eq_one_of_dvd_one (by exact_mod_cast divides)

theorem land (full : ∀ B : Letter, B.det = 1 → Shadow X B) (prim : Primitive v) (mn : m ≠ 0) :
    (∃ A : Letter, Spells X A ∧ Primitive (A *ᵥ v) ∧ (A *ᵥ v) 1 ≡ 1 [ZMOD m]) ∧
    (∃ B : Letter, Spells X B.adjugate ∧ B.det = 1 ∧ Primitive (B *ᵥ v) ∧
      (B *ᵥ v) 1 ≡ 1 [ZMOD m]) := by
  have base : Primitive ![0, 1] := (primitive_iff _).mpr isCoprime_one_right
  obtain ⟨M, det, -, send⟩ := connector (m := 1) prim base (Subsingleton.elim _ _)
  constructor
  · obtain ⟨A, eq, same, word⟩ := full M det m mn
    exact ⟨A, word, unimodularImage prim (eq.trans det),
      by simpa [send] using same.act v 1⟩
  · have inverse : M.adjugate.det = 1 := by rw [Matrix.det_adjugate, det, one_pow]
    obtain ⟨B, eq, same, word⟩ := full M.adjugate inverse m mn
    have clean : B.adjugate.det = 1 := by rw [Matrix.det_adjugate, eq, inverse, one_pow]
    have twice (C : Letter) : C.adjugate.adjugate = C := by
      simp [Matrix.adjugate_adjugate']
    have align : Fits m B.adjugate M := by rw [← twice M]; exact same.adj
    exact ⟨_, by rw [twice]; exact word, clean, unimodularImage prim clean,
      by simpa [send] using align.act v 1⟩

end MatrixMortality.Cusp
