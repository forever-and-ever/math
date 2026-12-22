import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

/-!
# Arbitrary gaps between a bounded number of exceptional letters

In the split case a zero sum forces two exponents close together.
For translations with nonaffine separators, one gap is small in
absolute value. Either branch removes a variable by a linear test.
-/

namespace MatrixMortality.PowerGaps

section Split

variable {K : Type*} [NormedField K] {q : K}

private theorem tail (big : 1 ≤ ‖q‖) (l : List (K × ℕ)) (m : ℕ)
    (cap : ∀ x ∈ l, x.2 ≤ m) :
    ‖(l.map fun x => x.1*q^x.2).sum‖ ≤ (l.map fun x => ‖x.1‖).sum * ‖q‖^m := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ (ih fun y h => cap y (List.mem_cons_of_mem _ h)))
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ big (cap x List.mem_cons_self)) (norm_nonneg _)

/-- A leading exponent separated by d cannot cancel once its scaled
coefficient exceeds the sum of all the other coefficient norms. -/
theorem cluster {l : List (K × ℕ)} {c : K} {d n : ℕ} (big : 1 < ‖q‖)
    (wide : (l.map fun x => ‖x.1‖).sum < ‖c‖ * ‖q‖^d)
    (cancel : c*q^n + (l.map fun x => x.1*q^x.2).sum = 0) :
    ∃ x ∈ l, n < x.2 + d := by
  by_contra! far
  have shift : ∀ x ∈ l, x.2 ≤ n-d := fun x h => Nat.le_sub_of_add_le (far x h)
  by_cases short : n < d
  · have empty : l = [] := by
      cases l with
      | nil => rfl
      | cons x xs =>
        have := far x List.mem_cons_self
        omega
    have nz : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans big)
    have gone : c = 0 := by simpa [empty, nz] using cancel
    simp [empty, gone] at wide
  have eq : (l.map fun x => x.1*q^x.2).sum = -(c*q^n) := eq_neg_of_add_eq_zero_right cancel
  have bound := tail big.le l (n-d) shift
  rw [eq, norm_neg, norm_mul, norm_pow] at bound
  have fail := bound.trans_lt (mul_lt_mul_of_pos_right wide
    (pow_pos (zero_lt_one.trans big) (n-d)))
  rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_not_gt short)] at fail
  exact fail.false

end Split

/-- A translation followed by a fractional linear map with a finite pole. -/
structure Bend where
  /-- Translation length. -/
  gap : ℚ
  /-- Image of infinity. -/
  center : ℚ
  /-- Numerator after removing the constant part. -/
  gain : ℚ
  /-- Preimage of infinity. -/
  pole : ℚ

/-- Infinity is represented by none. -/
def Bend.act (b : Bend) : Option ℚ → Option ℚ
  | none => some b.center
  | some x => if x+b.gap = b.pole then none
    else some (b.center + b.gain/(x+b.gap-b.pole))

/-- A uniform radius for the finite data. -/
def Bend.fits (b : Bend) (r : ℚ) : Prop :=
  |b.center|+1 ≤ r ∧ |b.gain| ≤ r ∧ |b.pole| ≤ r

private theorem sweep {r x : ℚ} (l : List Bend) (start : |x| ≤ r)
    (bounded : ∀ b ∈ l, b.fits r) (far : ∀ b ∈ l, 3*r < |b.gap|) :
    ∃ y, l.foldl (fun z b => b.act z) (some x) = some y ∧ |y| ≤ r := by
  induction l generalizing x with
  | nil => exact ⟨x, rfl, start⟩
  | cons b bs ih =>
    obtain ⟨center, gain, pole⟩ := bounded b List.mem_cons_self
    have sep : r < |x+b.gap-b.pole| := by
      have small := abs_sub (x+b.gap) x
      rw [add_sub_cancel_left] at small
      have sub := abs_sub (x+b.gap-b.pole) (-b.pole)
      rw [sub_neg_eq_add, sub_add_cancel] at sub
      linarith [abs_neg b.pole, far b List.mem_cons_self]
    have pos := (abs_nonneg _).trans_lt (gain.trans_lt sep)
    have safe : x+b.gap ≠ b.pole := sub_ne_zero.mp (abs_pos.mp pos)
    have keep : |b.center+b.gain/(x+b.gap-b.pole)| ≤ r := by
      refine (abs_add_le _ _).trans (le_trans (add_le_add_right ?_ _) center)
      rw [abs_div, div_le_iff₀ pos, one_mul]
      exact gain.trans sep.le
    rw [List.foldl_cons, Bend.act, if_neg safe]
    exact ih keep (fun a ha => bounded a (List.mem_cons_of_mem _ ha))
      (fun a ha => far a (List.mem_cons_of_mem _ ha))

/-- A hit with finite endpoints has at least one small translation,
possibly the final translation after the last change of coordinates. -/
theorem short {r x y t : ℚ} {l : List Bend} (start : |x| ≤ r) (goal : |y| ≤ r)
    (bounded : ∀ b ∈ l, b.fits r)
    (hit : l.foldl (fun z b => b.act z) (some x) = some (y-t)) :
    |t| ≤ 3*r ∨ ∃ b ∈ l, |b.gap| ≤ 3*r := by
  by_contra! long
  obtain ⟨z, hz, size⟩ := sweep l start bounded long.2
  have eq := Option.some.inj (hit.symm.trans hz)
  have small := abs_sub y z
  rw [show y-z = t by rw [← eq, sub_sub_cancel]] at small
  linarith [long.1, abs_nonneg x]

end MatrixMortality.PowerGaps
