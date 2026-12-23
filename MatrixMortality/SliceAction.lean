import MatrixMortality.SliceSwap

/-!
# Conjugation on the principal subgroup

First retain only membership. This suffices to show invariance
under every conjugation and lets the middle translation be removed.
Then retain the entire coset to obtain the commutator conclusion.
-/

namespace MatrixMortality.PowerSlice

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup ModularGroup
open scoped MatrixGroups

section Group

variable {G : Type*} [Group G] (P H : Subgroup G) (normal : P.Normal)

include normal

/-- Conjugations preserving membership in H on P. -/
def respects : Subgroup G where
  carrier := {g | ∀ x ∈ P, x ∈ H ↔ g*x*g⁻¹ ∈ H}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb x hx
    exact (hb x hx).trans (by simpa [mul_assoc] using ha _ (normal.conj_mem x hx b))
  inv_mem' := by
    intro g hg x hx
    simpa [mul_assoc] using (hg _ (normal.conj_mem x hx g⁻¹)).symm

/-- Conjugations preserving the H-coset on P. -/
def inert : Subgroup G where
  carrier := {g | ∀ x ∈ P, g*x*g⁻¹*x⁻¹ ∈ H}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb x hx
    have prod := H.mul_mem (ha _ (normal.conj_mem x hx b)) (hb x hx)
    convert prod using 1
    group
  inv_mem' := by
    intro g hg x hx
    have inv := H.inv_mem (hg _ (normal.conj_mem x hx g⁻¹))
    convert inv using 1
    group

end Group

variable {N : ℕ} {d : ℤ} {H : Subgroup SL(2, ℤ)}

private theorem topFromUnit (L : Subgroup SL(2, ℤ)) (unit : IsCoprime d (N : ℤ))
    (step : T ^ (N : ℤ) ∈ L) (extra : T ^ (-d) ∈ L) : T ∈ L := by
  obtain ⟨i, j, eq⟩ := unit
  have cost : (-d)*(-i)+(N : ℤ)*j = 1 := by linear_combination eq
  have prod := L.mul_mem (L.zpow_mem extra (-i)) (L.zpow_mem step j)
  rwa [← _root_.zpow_mul, ← _root_.zpow_mul, ← _root_.zpow_add, cost, zpow_one] at prod

private theorem fullByShears (L : Subgroup SL(2, ℤ)) (top : T ∈ L) (low : W 1 ∈ L)
    (g : SL(2, ℤ)) : g ∈ L := by
  have turn : T⁻¹ * W 1 * T⁻¹ = S := by
    ext i j
    rw [coe_mul, coe_mul, coe_S, coe_inv, coe_T]
    fin_cases i <;> fin_cases j <;> simp [W, Matrix.adjugate_fin_two]
  have all : Subgroup.closure {S,T} ≤ L := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ (rfl | h)
    · exact turn ▸ L.mul_mem (L.mul_mem (L.inv_mem top) low) (L.inv_mem top)
    · exact (Set.mem_singleton_iff.mp h).symm ▸ top
  exact all (by rw [_root_.SpecialLinearGroup.SL2Z_generators]; exact Subgroup.mem_top g)

/-- Exchanging membership for a single unit exponent forces it to
be preserved by every conjugation. -/
theorem preserve (unit : IsCoprime d (N : ℤ))
    (top : T ^ (N : ℤ) ∈ H) (low : W 1 ∈ H)
    (turn : ∀ x ∈ Gamma N, x ∈ H ↔ T^(-d)*x*(T^(-d))⁻¹ ∈ H)
    (g : SL(2, ℤ)) : g ∈ respects (Gamma N) H (Gamma_normal N) := by
  let L := respects (Gamma N) H (Gamma_normal N)
  have part : H ≤ L := by
    intro a ha x _
    rw [H.mul_mem_cancel_right (H.inv_mem ha), H.mul_mem_cancel_left ha]
  exact fullByShears L (topFromUnit L unit (part top) turn) (part low) g

/-- Once membership is invariant, a coset equality at one unit step
gives all commutators with the principal subgroup. -/
theorem centralize (unit : IsCoprime d (N : ℤ)) (top : T ^ (N : ℤ) ∈ H) (low : W 1 ∈ H)
    (stable : ∀ g, g ∈ respects (Gamma N) H (Gamma_normal N))
    (turn : ∀ x ∈ Gamma N, T^(-d)*x*(T^(-d))⁻¹*x⁻¹ ∈ H)
    (g : SL(2, ℤ)) : g ∈ inert (Gamma N) H (Gamma_normal N) := by
  let L := inert (Gamma N) H (Gamma_normal N)
  have step : T ^ (N : ℤ) ∈ L := by
    intro x _
    have inside : T ^ (N : ℤ) ∈ Gamma N := by
      rw [Gamma_mem, coe_T_zpow]
      simp
    have key := (stable x _ ((Gamma N).inv_mem inside)).mp (H.inv_mem top)
    simpa [mul_assoc] using H.mul_mem top key
  have one := topFromUnit L unit step turn
  have other : W 1*T*(W 1)⁻¹ ∈ L := by
    intro x hx
    have z := one _ ((Gamma_normal N).conj_mem x hx (W 1)⁻¹)
    have prod := H.mul_mem (H.mul_mem low z) (H.inv_mem low)
    convert prod using 1
    group
  have recover : T⁻¹ * (W 1*T*(W 1)⁻¹)⁻¹ * T = W 1 := by
    decide
  have bottom := L.mul_mem (L.mul_mem (L.inv_mem one) (L.inv_mem other)) one
  exact fullByShears L one (recover ▸ bottom) g

end MatrixMortality.PowerSlice
