import MatrixMortality.SliceShift

/-!
# A punctured progression of upper entries

The small divisor is taken from q−1 or q+1. Two matrices with
upper-left entry q replace the single matrix at a square divisor.
-/

namespace MatrixMortality.PowerSlice

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup ModularGroup
open scoped MatrixGroups

open Filter

variable {N : ℕ} {h q d r u z : ℤ} {G : SL(2, ℤ)}

private theorem product (sign : h*h = 1) (top : G 0 0 ≡ q^2 [ZMOD (N : ℤ)])
    (right : (N : ℤ) ∣ G 0 1) (eq : G 0 0*r = q*G 1 0+h) :
    G ∈ rotated N q := by
  let X : SL(2, ℤ) :=
    ⟨!![q, h*(q^2-G 0 0); r, h*(q*r-G 1 0)], by
      simp [Matrix.det_fin_two]
      linear_combination h*eq + sign⟩
  have left : (N : ℤ) ∣ X 0 1 :=
    dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp top) _
  have head : (X⁻¹*G : SL(2, ℤ)) 0 0 = q := by
    rw [coe_mul, coe_inv]
    simp [X, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination h*q*eq + q*sign
  have last : (N : ℤ) ∣ (X⁻¹*G : SL(2, ℤ)) 0 1 := by
    rw [coe_mul, coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_right right _)
      (dvd_mul_of_dvd_left (dvd_neg.mpr left) _)
  exact ((rotated N q).mul_mem_cancel_left
    ((rotated N q).inv_mem (rotatedMem (A := X) rfl left))).mp (rotatedMem head last)

private theorem hit (A : SL(2, ℤ)) (sign : h*h = 1)
    (first : A 0 0 ≡ 1 [ZMOD (N : ℤ)]) (mark : d*A 1 0 ≡ -1 [ZMOD (N : ℤ)])
    (tag : u ≡ d [ZMOD (N : ℤ)]) (square : u ≡ q^2 [ZMOD (N : ℤ)])
    (eq : q-h = u*A 0 0*z) (fee : z ≡ q*A 1 0 [ZMOD A 0 0]) :
    ∃ k : ℤ, A*T^((N : ℤ)*k)*(S*A*T^d)⁻¹ ∈ rotated N q := by
  obtain ⟨k, lift⟩ := Int.modEq_iff_add_fac.mp tag
  have turn : A*T^((N : ℤ)*k)*(S*A*T^d)⁻¹ = A*T^(-u)*A⁻¹*S⁻¹ := by
    rw [lift, _root_.zpow_add]
    group
  obtain ⟨r, pick⟩ := Int.modEq_iff_add_fac.mp fee
  refine ⟨k, turn.symm ▸ product (r := r) sign ?_ ?_ ?_⟩
  · rw [(spike A u).1]
    simpa using square.mul (first.pow 2)
  · have cost := (show u*A 0 0 ≡ d [ZMOD (N : ℤ)] by simpa using tag.mul first).mul_right (A 1 0)
    rw [(spike A u).2]
    simpa [sub_neg_eq_add, add_comm] using Int.modEq_iff_dvd.mp (cost.trans mark).symm
  · have bottom : (A*T^(-u)*A⁻¹*S⁻¹ : SL(2, ℤ)) 1 0 = u*A 0 0*A 1 0-1 := by
      have det := (Matrix.det_fin_two _).symm.trans (det_coe A)
      simp [coe_mul, coe_inv, coe_S, coe_T_zpow, Matrix.adjugate_fin_two, Matrix.mul_apply,
        Fin.sum_univ_two]
      linear_combination -det
    rw [(spike A u).1, bottom]
    linear_combination eq - u*A 0 0*pick

theorem shiftedExchange (level : 1 < N) (sign : h*h = 1) (unit : IsCoprime d (N : ℤ)) :
    Turns N (nearUnit N h ⊓ Filter.principal {q | q ≡ d [ZMOD (N : ℤ)]}) (d^2) := by
  intro A first mark
  have cop : IsCoprime (A 0 0) (A 1 0) := by
    refine ⟨A 1 1, -(A 0 1), ?_⟩
    linear_combination (Matrix.det_fin_two _).symm.trans (det_coe A)
  refine eventually_inf_principal.mpr ((splitShift level sign first cop).mono ?_)
  intro q test tag
  have good : q ≡ d [ZMOD (N : ℤ)] := tag
  obtain ⟨u, z, eq, fee, step⟩ := test (coprimeOfMod good.symm unit)
  exact hit A sign first mark (step.trans (good.pow 2)) step eq fee

/-- Every sufficiently deep *punctured* progression around either sign
works. The modulus is coprime to N. There is no sieve hypothesis. -/
theorem upperShift (center : PrincipalCenter N) (level : 1 < N) (sign : h*h = 1) :
    ∃ M : ℕ, 0 < M ∧ M.Coprime N ∧ ∀ q : ℕ, h < (q : ℤ) →
      (M : ℤ) ∣ (q : ℤ)-h → q.Coprime N → Gamma1 N ≤ upper N (q : ℤ) := by
  obtain ⟨m, clean, all⟩ := saturate (nearUnit N h) center level
    (fun d unit => ⟨d^2, unit.pow_left, shiftedExchange level sign unit⟩)
  have nz : m ≠ 0 := by
    intro eq
    have bad := Int.isUnit_iff.mp (clean.symm.isUnit_of_dvd (eq ▸ dvd_zero _))
    omega
  refine ⟨m.natAbs, Int.natAbs_pos.mpr nz, ?_, ?_⟩
  · simpa [Int.isCoprime_iff_nat_coprime] using clean
  · intro q pos cost unit
    exact all q pos (Int.natAbs_dvd.mp cost) (by simpa using unit)

end MatrixMortality.PowerSlice
