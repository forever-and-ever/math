import MatrixMortality.SliceShift

/-!
# Upper slices near any nonzero integer

One shear introduces the displacement h. The other adjusts a
factor of q−h, so a single matrix with upper left q suffices
for each exchange after multiplying by shears.
-/

namespace MatrixMortality.PowerSlice

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup ModularGroup
open scoped MatrixGroups

open Filter

variable {N : ℕ} {h q d u z : ℤ} {P : Set ℕ}

private theorem hit (A : SL(2, ℤ)) (free : IsCoprime q (N : ℤ))
    (first : A 0 0 ≡ 1 [ZMOD (N : ℤ)]) (mark : d*A 1 0 ≡ -1 [ZMOD (N : ℤ)])
    (tag : u ≡ d [ZMOD (N : ℤ)]) (eq : q-h = u*A 0 0*z)
    (fee : z ≡ A 0 0+A 1 0*h [ZMOD (N : ℤ)*(A 0 0*h)]) :
    ∃ k : ℤ, A*T^((N : ℤ)*k)*(S*A*T^d)⁻¹ ∈ rotated N q := by
  obtain ⟨up, low⟩ := rotatedShears free
  obtain ⟨k, lift⟩ := Int.modEq_iff_add_fac.mp tag
  obtain ⟨j, pick⟩ := Int.modEq_iff_add_fac.mp fee.symm
  let G := A*T^(-u)*A⁻¹*S⁻¹
  let Z := T^((N : ℤ)*j)*W 1^h
  have turn : A*T^((N : ℤ)*k)*(S*A*T^d)⁻¹ = G := by
    unfold G
    rw [lift, _root_.zpow_add]
    group
  have paid : Z ∈ rotated N q := by
    unfold Z
    rw [_root_.zpow_mul]
    exact (rotated N q).mul_mem ((rotated N q).zpow_mem up _) ((rotated N q).zpow_mem low _)
  have top : (G*Z : SL(2, ℤ)) 0 0 = q := by
    rw [coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [G, (spike A u).1, (spike A u).2, Z, coe_mul, coe_T_zpow, Wpow]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one]
    linear_combination -eq - u*A 0 0*pick
  have right : (N : ℤ) ∣ G 0 1 := by
    have cost := (show u*A 0 0 ≡ d [ZMOD (N : ℤ)] by simpa using tag.mul first).mul_right (A 1 0)
    rw [show G 0 1 = _ from (spike A u).2]
    simpa [sub_neg_eq_add, add_comm] using Int.modEq_iff_dvd.mp (cost.trans mark).symm
  have last : (N : ℤ) ∣ (G*Z : SL(2, ℤ)) 0 1 := by
    rw [coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    have step : (N : ℤ) ∣ Z 0 1 := by
      simp [Z, coe_T_zpow, Wpow, Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_right step _) (dvd_mul_of_dvd_left right _)
  exact ⟨k, turn.symm ▸ ((rotated N q).mul_mem_cancel_right paid).mp (rotatedMem top last)⟩

theorem shiftedExchange (rich : Rich P) (level : 1 < N) (nz : h ≠ 0)
    (unit : IsCoprime d (N : ℤ)) :
    Turns N (puncture P h ⊓ Filter.principal {q | q ≡ d [ZMOD (N : ℤ)]}) d := by
  intro A first mark
  have cop : IsCoprime (A 0 0) (A 1 0) := by
    refine ⟨A 1 1, -(A 0 1), ?_⟩
    linear_combination (Matrix.det_fin_two _).symm.trans (det_coe A)
  have clean := coprimeOfMod first.symm isCoprime_one_left
  have down := (coprimeOfMod mark.symm isCoprime_one_left.neg_left).of_mul_left_right
  have live : A 1 0 ≠ 0 := by
    intro eq
    have bad := Int.isUnit_iff.mp (down.symm.isUnit_of_dvd (eq ▸ dvd_zero _))
    omega
  obtain ⟨p, hp, big, prime, mod⟩ := rich (mul_ne_zero (by omega) live)
    (clean.mul_right cop) h.natAbs
  obtain ⟨m, lift⟩ := Int.modEq_iff_add_fac.mp mod.symm
  let w := T^((N : ℤ)*m)
  let X := w*A
  have head : X 0 0 = (p : ℤ) := by
    simp [X, w, coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination -lift
  have tail : X 1 0 = A 1 0 := by simp [X, w]
  have one := (mod.of_mul_right _).trans first
  have cost := splitShift rich level nz hp prime (primeAvoids prime nz big).symm one
    (coprimeOfMod (mod.of_mul_left _).symm cop)
  refine eventually_inf_principal.mpr (cost.mono ?_)
  intro q test tag
  have same : q ≡ d [ZMOD (N : ℤ)] := tag
  have free := coprimeOfMod same.symm unit
  obtain ⟨u, z, eq, fee, step⟩ := test free ((same.mul_right _).trans mark)
  obtain ⟨up, low⟩ := rotatedShears free
  have hw : w ∈ rotated N q := by
    unfold w
    rw [_root_.zpow_mul]
    exact (rotated N q).zpow_mem up _
  have turn : S*w*S⁻¹ ∈ rotated N q := by
    rw [show S*w*S⁻¹ = _ from turnTop ((N : ℤ)*m)]
    exact (rotated N q).zpow_mem low _
  obtain ⟨k, word⟩ := hit (u := u) (z := z) (h := h) X free (head.symm ▸ one)
    (by rw [tail]; exact mark) (step.trans same) (by rw [head]; exact eq)
    (by rw [head, tail]; exact fee)
  refine ⟨k, ?_⟩
  have key := (rotated N q).mul_mem ((rotated N q).inv_mem hw) ((rotated N q).mul_mem word turn)
  convert key using 1
  unfold X
  group

/-- First powers of finitely many primes suffice around each nonzero
integer. The only external group input is the central quotient lemma. -/
theorem upperShift (rich : Rich P) (center : PrincipalCenter N) (level : 1 < N) (nz : h ≠ 0) :
    ∃ R : Finset ℕ, (∀ p ∈ R, p ∈ P ∧ p.Prime) ∧ ∀ q : ℤ, q ≠ h →
      (∀ p ∈ R, (p : ℤ) ∣ q-h) → IsCoprime q (N : ℤ) → Gamma1 N ≤ upper N q :=
  saturate (puncture P h) center level
    (fun d unit => ⟨d, unit, shiftedExchange rich level nz unit⟩)

/-- The prime factors of the squarefree modulus may be taken arbitrarily large. -/
theorem upperShiftAbove (B : ℕ) (center : PrincipalCenter N) (level : 1 < N) (nz : h ≠ 0) :
    ∃ R : Finset ℕ, (∀ p ∈ R, B < p ∧ p.Prime) ∧ ∀ q : ℤ, q ≠ h →
      (∀ p ∈ R, (p : ℤ) ∣ q-h) → IsCoprime q (N : ℤ) → Gamma1 N ≤ upper N q :=
  upperShift (richAbove B) center level nz

end MatrixMortality.PowerSlice
