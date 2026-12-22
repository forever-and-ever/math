import MatrixMortality.PeakWord

/-! # A repeated factor costs determinant powers

While every forward letter loses a factor seven, a common future
of length k forces the determinant of the two current columns to
be divisible by 7ᵏ. Distinct lines then require large heights.
-/

namespace MatrixMortality.Peak
open PrimitiveResidue
open scoped Matrix

/-- Signed area of two integral columns. -/
def area (x y : Column) := x 0 * y 1 - x 1 * y 0

private theorem pull_area (w : List Bool) (x y : Column) :
    area (pull w x) (pull w y) = (7 : ℤ)^w.length * area x y := by
  have step (a : Bool) (v z : Column) :
      area ((letter a).adjugate *ᵥ v) ((letter a).adjugate *ᵥ z) = 7 * area v z := by
    cases a <;> simp [area, letter, Matrix.adjugate_fin_two,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  induction w with
  | nil => simp [pull]
  | cons a w ih => rw [pull, pull, step, ih, List.length_cons, pow_succ', mul_assoc]

private theorem size (x y : Column) : (area x y).natAbs ≤ height x * height y := by
  refine (Int.natAbs_sub_le _ _).trans ?_
  rw [Int.natAbs_mul, Int.natAbs_mul, height, height, add_mul, mul_add, mul_add]
  omega

private theorem forward_cost (w : List Bool) (y : Column) :
    7^w.length * height y ≤ 10^w.length * height (pull w y) := by
  induction w with
  | nil => simp [pull]
  | cons a w ih =>
    let x := (letter a).adjugate *ᵥ pull w y
    have gain : 7 * height (pull w y) ≤ 10 * height x := by
      have cost : height (letter a *ᵥ x) = 7 * height (pull w y) := by
        rw [show letter a *ᵥ x = _ from cancel_step a (pull w y)]
        simp [height, Int.natAbs_mul, mul_add]
      rw [← cost]
      have cap : high (letter a) ≤ 10 := by cases a <;> decide
      exact (upper _ _).trans (Nat.mul_le_mul_right _ cap)
    rw [List.length_cons, pow_succ' 7, pow_succ 10, mul_assoc, mul_assoc]
    exact (Nat.mul_le_mul_left 7 ih).trans
      (by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ gain)

/-- At most one line of height at most H can have this full-division
prefix once 7 to the power of its length exceeds H². -/
theorem separated (w : List Bool) (x y : Column)
    (diff : area (pull w x) (pull w y) ≠ 0) :
    7^w.length ≤ height (pull w x) * height (pull w y) := by
  have live : 0 < (area x y).natAbs :=
    Int.natAbs_pos.mpr (fun eq => diff (by rw [pull_area, eq, mul_zero]))
  refine le_trans ?_ (size _ _)
  rw [pull_area, Int.natAbs_mul, Int.natAbs_pow]
  exact Nat.le_mul_of_pos_right _ live

/-- The words u and v reach two different lines from s. If both lines
still have a common block w to read with full division, that block
cannot be long compared with the earlier costs. -/
theorem repeat_bound (u v w : List Bool) (s x y : Column)
    (left : pull u (pull w x) = s) (right : pull v (pull w y) = s)
    (diff : area (pull w x) (pull w y) ≠ 0) :
    7^(u.length+v.length+w.length) ≤ 10^(u.length+v.length) * height s ^ 2 := by
  have sep := separated w x y diff
  rw [pow_add, pow_add, pow_add, pow_two]
  refine (Nat.mul_le_mul_left _ sep).trans ?_
  rw [mul_mul_mul_comm, mul_mul_mul_comm (10^_) (10^_)]
  exact Nat.mul_le_mul (by rw [← left]; exact forward_cost u _) (by
    rw [← right]
    exact forward_cost v _)

end MatrixMortality.Peak
