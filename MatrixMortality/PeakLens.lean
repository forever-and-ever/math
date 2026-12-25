import MatrixMortality.PeakRepeat

/-!
# The area cost of two hits

For equal content and equal word, replace each orbit pair by the
second input coordinate and the first output coordinate. Their
determinants are now multiples of a large entry of the product.
-/

namespace MatrixMortality.Peak
open PrimitiveResidue
open scoped Matrix

/-- Product in time order. -/
def product : List Bool → Letter
  | [] => 1
  | a :: w => product w * letter a

private theorem action (w : List Bool) (x : Column) : product w *ᵥ x = push w x := by
  induction w generalizing x with
  | nil => exact Matrix.one_mulVec _
  | cons a w ih => rw [product, ← Matrix.mulVec_mulVec, ih, push]

/-- Growth factors with common denominator three. -/
def gain (a : Bool) : ℤ := if a then 27 else 13

private def Narrow (x : Column) : Prop :=
  0 ≤ x 0 ∧ 2*x 0 ≤ x 1 ∧ x 1 ≤ 4*x 0

private theorem expand (w : List Bool) (x : Column) (hx : Narrow x) :
    Narrow (push w x) ∧ (w.map gain).prod * (x 0+x 1) ≤
      3^w.length * (push w x 0+push w x 1) := by
  induction w generalizing x with
  | nil => simpa [push] using hx
  | cons a w ih =>
    let z := letter a *ᵥ x
    obtain ⟨cone, step⟩ : Narrow z ∧ gain a * (x 0+x 1) ≤ 3 * (z 0+z 1) := by
      unfold Narrow at hx
      cases a <;> simp [Narrow, z, gain, letter, dotProduct,
        Fin.sum_univ_two] <;> omega
    obtain ⟨endCone, rest⟩ := ih z cone
    have nonneg : 0 ≤ (w.map gain).prod :=
      List.prod_nonneg (fun i h => by
        obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
        cases b <;> decide)
    refine ⟨endCone, ?_⟩
    rw [push, List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    calc
      _ = (w.map gain).prod * (gain a * (x 0+x 1)) := by ring
      _ ≤ (w.map gain).prod * (3 * (z 0+z 1)) := mul_le_mul_of_nonneg_left step nonneg
      _ = 3 * ((w.map gain).prod * (z 0+z 1)) := by ring
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left rest (by decide)

private theorem compare (w : List Bool) {x y : Column} (h : x ≤ y) : push w x ≤ push w y := by
  induction w generalizing x y with
  | nil => exact h
  | cons a w ih =>
    have h₀ : x 0 ≤ y 0 := h 0
    have h₁ : x 1 ≤ y 1 := h 1
    refine ih fun i => ?_
    cases a <;> fin_cases i <;>
      simp [letter, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> omega

/-- Every entry of a nonempty product grows at the stated rate,
uniformly in the first and last letters. -/
theorem expansion (a : Bool) (w : List Bool) (i j : Fin 2) :
    ((a :: w).map gain).prod ≤ 15 * 3^(a :: w).length * product (a :: w) i j := by
  let v : Column := ![1,2]
  obtain ⟨cone, growth⟩ := expand w v (by unfold Narrow; decide)
  have row : push w v 0 + push w v 1 ≤ 5 * push w v i := by
    unfold Narrow at cone
    fin_cases i <;> simp <;> omega
  have lower : gain a • v ≤ (27 : ℤ) • (letter a).col j := by
    intro k
    cases a <;> fin_cases j <;> fin_cases k <;> decide
  have upper := compare w lower i
  rw [← action, ← action, Matrix.mulVec_smul, Matrix.mulVec_smul, action,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at upper
  change gain a * push w v i ≤ 27 * product (a :: w) i j at upper
  have h := growth.trans (mul_le_mul_of_nonneg_left row (by positivity))
  change (w.map gain).prod * 3 ≤ _ at h
  rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
  have pos : 0 ≤ gain a := by cases a <;> decide
  linarith only [mul_le_mul_of_nonneg_left h pos,
    mul_le_mul_of_nonneg_left upper (show (0 : ℤ) ≤ 3^w.length by positivity)]

private def Visible (x : Column) : Prop :=
  (x 0 : ZMod 7) ≠ 0 ∧ ((x 1 : ZMod 7) = 0 ∨ (x 1 : ZMod 7) = 4*x 0)

private theorem unit (w : List Bool) : IsCoprime (7 : ℤ) (product w 0 0) := by
  have persist (x : Column) (h : Visible x) : Visible (push w x) := by
    induction w generalizing x with
    | nil => exact h
    | cons a w ih =>
      have step : ∀ s t : ZMod 7, s ≠ 0 → (t = 0 ∨ t = 4*s) →
          (2*s+t ≠ 0 ∧ s+4*t = 4*(2*s+t)) ∧ (3*s+2*t ≠ 0) := by decide
      have ok := step _ _ h.1 h.2
      refine ih (letter a *ᵥ x) ?_
      cases a <;> simp [Visible, letter, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        show (7 : ZMod 7) = 0 by decide]
      · exact ⟨ok.1.1, Or.inr ok.1.2⟩
      · exact ok.2
  have live := persist (Pi.single 0 1) (by unfold Visible; decide)
  rw [← action, Matrix.mulVec_single_one] at live
  refine Int.isCoprime_iff_gcd_eq_one.mpr ?_
  change Nat.Coprime 7 (product w 0 0).natAbs
  refine (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr fun dvd => live.1 ?_
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr (Int.ofNat_dvd_left.mpr dvd)

/-- All nonzero signed areas of the projected pairs are integer
multiples of the upper left entry, regardless of the common loss. -/
theorem lens (w : List Bool) (k : ℕ) (x y z t : Column)
    (left : push w x = (7 : ℤ)^k • z) (right : push w y = (7 : ℤ)^k • t)
    (diff : area x y ≠ 0) :
    ∃ b : ℤ, b ≠ 0 ∧ z 0*y 1 - t 0*x 1 = product w 0 0 * b := by
  let A := product w
  have row (v s : Column) (h : push w v = (7 : ℤ)^k • s) :
      A 0 0 * v 0 + A 0 1 * v 1 = 7^k * s 0 := by
    rw [← action] at h
    simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 0
  have cross : A 0 0 * area x y = 7^k * (z 0*y 1 - t 0*x 1) := by
    unfold area
    linear_combination y 1 * row x z left - x 1 * row y t right
  have div : (7 : ℤ)^k ∣ area x y :=
    (unit w).pow_left.dvd_of_dvd_mul_left ⟨_, cross⟩
  obtain ⟨b, hb⟩ := div
  refine ⟨b, fun zero => diff (by rw [hb, zero, mul_zero]), ?_⟩
  rw [hb, mul_left_comm] at cross
  exact mul_left_cancel₀ (by positivity : (7 : ℤ)^k ≠ 0) cross.symm

end MatrixMortality.Peak
