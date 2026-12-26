import Mathlib.Algebra.Order.Archimedean.Basic
import MatrixMortality.CongruenceBlindOrbit

/-!
# Getting both signs from one-sided shear alphabets

A turn appends a lower and an upper shear. If the bottom right entry changes
sign at each turn, the image of zero decreases. Once the bottom row has
the prescribed arithmetic form, reversing the word about a large upper
shear produces a lower shear of the missing sign.
-/

namespace MatrixMortality.ShearTurn

open CongruenceBlindOrbit
open scoped Matrix

local notation "Plate" => Square₂ ℚ

/-- Reflection across the secondary diagonal. On shear words this is reversal. -/
def flip (A : Plate) : Plate := !![A 1 1, A 0 1; A 1 0, A 0 0]

/-- The two directions of a word together with its determinant certificate. -/
structure Spelt (S : Submonoid Plate) (A : Plate) : Prop where
  forward : A ∈ S
  reverse : flip A ∈ S
  det : A.det = 1

variable {S : Submonoid Plate} {A B W : Plate}

theorem flip_mul (A B : Plate) : flip (A * B) = flip B * flip A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [flip, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem Spelt.mul (a : Spelt S A) (b : Spelt S B) : Spelt S (A * B) :=
  ⟨S.mul_mem a.forward b.forward, by rw [flip_mul]; exact S.mul_mem b.reverse a.reverse,
    by rw [Matrix.det_mul, a.det, b.det, mul_one]⟩

theorem Spelt.lower {x : ℚ} (h : lowerShear x ∈ S) : Spelt S (lowerShear x) :=
  ⟨h,h,by simp [lowerShear, Matrix.det_fin_two]⟩

theorem Spelt.upper {x : ℚ} (h : upperShear x ∈ S) : Spelt S (upperShear x) :=
  ⟨h,h,by simp [upperShear, Matrix.det_fin_two]⟩

/-- Right multiplication by a pair of legal shears. -/
def step (A : Plate) (v u : ℚ) : Plate := A * lowerShear (-v) * upperShear u

/-- A finite sequence of turns, each crossing zero in the bottom right entry. -/
inductive Chase (S : Submonoid Plate) (A : Plate) : Plate → Prop where
  | start : Chase S A A
  | turn {W : Plate} {v u : ℚ} (prior : Chase S A W)
      (lower : lowerShear (-v) ∈ S) (upper : upperShear u ∈ S)
      (pos : 0 < u) (cross : W 1 1 * step W v u 1 1 < 0) : Chase S A (step W v u)

private theorem step_falls {u v : ℚ} (det : W.det = 1)
    (pos : 0 < u) (cross : W 1 1 * step W v u 1 1 < 0) :
    step W v u 0 1 / step W v u 1 1 < W 0 1 / W 1 1 := by
  have left := left_ne_zero_of_mul cross.ne
  have right := right_ne_zero_of_mul cross.ne
  have difference :
      step W v u 0 1 / step W v u 1 1 - W 0 1 / W 1 1 =
        u / (W 1 1 * step W v u 1 1) := by
    field_simp
    rw [Matrix.det_fin_two] at det
    simp [step, Matrix.mul_apply, Fin.sum_univ_two, lowerShear, upperShear]
    linear_combination u * det
  exact sub_neg.mp (difference ▸ div_neg_of_pos_of_neg pos cross)

theorem Chase.falls (a : Spelt S A) (path : Chase S A W) :
    Spelt S W ∧ W 0 1 / W 1 1 ≤ A 0 1 / A 1 1 := by
  induction path with
  | start => exact ⟨a,le_rfl⟩
  | turn _ lower upper pos cross ih =>
    exact ⟨(ih.1.mul (.lower lower)).mul (.upper upper),
      (step_falls ih.1.det pos cross).le.trans ih.2⟩

/-- No inverse: the middle parameter need only be available in the forward direction. -/
theorem Spelt.sandwich (spelt : Spelt S W) (nz : W 1 1 ≠ 0)
    (middle : upperShear (-2 * (W 0 1 / W 1 1)) ∈ S) :
    lowerShear (2 * (W 1 0 / W 1 1)) ∈ S := by
  have det := spelt.det
  rw [Matrix.det_fin_two] at det
  have product : flip W * upperShear (-2 * (W 0 1 / W 1 1)) * W =
      lowerShear (2 * (W 1 0 / W 1 1)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [flip, upperShear, lowerShear, Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp
      linear_combination det
    · field_simp
      ring
    · field_simp
      linear_combination 2 * W 1 0 * det
    · field_simp
      linear_combination det
  rw [← product]
  exact S.mul_mem (S.mul_mem spelt.reverse middle) spelt.forward

/-- One shear beyond zero suffices to turn an entire tail into the whole
additive subgroup of parameters. -/
theorem signed {J : AddSubgroup ℚ} {K r : ℚ}
    (tail : ∀ t ∈ J, K < t → lowerShear (-t) ∈ S)
    (pos : 0 < r) (mem : r ∈ J) (opposite : lowerShear r ∈ S)
    (t : ℚ) (ht : t ∈ J) : lowerShear t ∈ S := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((K+t)/r)
  have large : K < n • r - t := by
    rw [nsmul_eq_mul]
    exact lt_sub_iff_add_lt.mpr ((div_lt_iff₀ pos).mp hn)
  have power : lowerShear (n • r) ∈ S := by
    clear large hn
    induction n with
    | zero =>
      rw [zero_smul, show lowerShear (0 : ℚ) = 1 by decide]
      exact S.one_mem
    | succ n ih =>
      rw [succ_nsmul, ← lowerShear_mul]
      exact S.mul_mem ih opposite
  have both := S.mul_mem power (tail _ (J.sub_mem (J.nsmul_mem mem n) ht) large)
  rwa [lowerShear_mul, show n • r + -(n • r - t) = t by abel] at both

/-- The arithmetic input consists of a crossing path whose final two ratios
lie in the specified additive groups, with positive lower ratio. -/
theorem sweep {I J : AddSubgroup ℚ} {K : ℚ}
    (upper : ∀ t ∈ I, K < t → upperShear t ∈ S)
    (lower : ∀ t ∈ J, K < t → lowerShear (-t) ∈ S)
    (a : Spelt S A) (far : K < -2 * (A 0 1 / A 1 1))
    (path : Chase S A W) (pos : 0 < W 1 0 / W 1 1)
    (top : W 0 1 / W 1 1 ∈ I) (bottom : W 1 0 / W 1 1 ∈ J) :
    ∀ t ∈ J, lowerShear t ∈ S := by
  obtain ⟨spelt,le⟩ := path.falls a
  have nz : W 1 1 ≠ 0 := fun eq => by rw [eq, div_zero] at pos; exact pos.false
  have middle := upper (-2 * (W 0 1 / W 1 1))
    (by rw [neg_mul, two_mul]; exact I.neg_mem (I.add_mem top top)) (by linarith)
  exact signed lower (mul_pos (by decide) pos) (by rw [two_mul]; exact J.add_mem bottom bottom)
    (spelt.sandwich nz middle)

end MatrixMortality.ShearTurn
