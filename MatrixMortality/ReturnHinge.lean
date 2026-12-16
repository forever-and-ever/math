import MatrixMortality.ReturnFamily
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# A two-dimensional interface with a separator at wait two

After the rank-two cut, two waits give affine motions. The next two give an
outer product and a projective map with a pole. The same pair of points
determines the outer product and the two fixed lines of the normalized map.
-/

namespace MatrixMortality.ReturnHinge

open ReturnFamily
open scoped Matrix

/-- The cut reads the affine chart y = v x − b and writes back x = y + b. -/
structure Hinge where
  /-- Slope of the toggle. -/
  v : ℚ
  /-- Ratio of the reset slope to the toggle slope. -/
  h : ℚ
  /-- Translation between the two charts. -/
  b : ℚ
  /-- Kernel coordinate of the separator in the entrance chart. -/
  k : ℚ
  /-- Image coordinate before the two diagonal scalings. -/
  c : ℚ
  /-- Parameter whose square weights the second summand of the hinge. -/
  a : ℚ

namespace Hinge

variable (p : Hinge)

/-- The coefficient on the complementary line after diagonal scaling. -/
def beta : ℚ := (p.k-p.h*p.c)/(p.k-p.c)

/-- The full-rank letter. -/
def clock : Square (Fin 3) ℚ :=
  !![p.h, 0, -p.h^2*p.k;
     0, 1, -1;
     1/(p.k-p.c), -p.c/(p.k-p.c), (1+p.a^2)*p.beta-1-p.h]

/-- Lift a column into the invariant chart of the cut. -/
def enter : Matrix (Fin 3) (Fin 2) ℚ := !![p.v, -p.b; 0, 1; 0, 0]

/-- Drop the third coordinate and restore the original origin. -/
def exitChart : Matrix (Fin 2) (Fin 3) ℚ := !![1, p.b, 0; 0, 1, 0]

/-- The entire, untruncated return alphabet. -/
def letter := returnMatrix p.clock p.enter p.exitChart

/-- Exit column after two diagonal scalings. -/
def point (t : ℚ) : Fin 2 → ℚ := ![p.h^2*t+p.b, 1]

/-- Row annihilating the line whose entrance coordinate is t. -/
def test (t : ℚ) : Fin 2 → ℚ := ![p.v/(p.c-p.k), (-p.b-t)/(p.c-p.k)]

theorem determinant (diff : p.k ≠ p.c) : p.clock.det = p.h*p.a^2*p.beta := by
  have gap := sub_ne_zero.mpr diff
  simp [clock,Matrix.det_fin_three,beta]
  field_simp
  ring

theorem toggle : p.letter 0 = !![p.v, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [letter,returnMatrix,enter,exitChart,Matrix.mul_apply,Fin.sum_univ_succ]

theorem reset : p.letter 1 = !![p.h*p.v, (1-p.h)*p.b; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [letter,returnMatrix,enter,exitChart,clock,Matrix.mul_apply,Fin.sum_univ_succ]
  ring

theorem separator (diff : p.k ≠ p.c) :
    p.letter 2 = Matrix.vecMulVec (p.point p.c) (p.test p.k) := by
  have gap := sub_ne_zero.mpr diff
  have reverse := sub_ne_zero.mpr diff.symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [letter,returnMatrix,enter,exitChart,clock,pow_two,point,test,Matrix.vecMulVec,
      Matrix.mul_apply,Fin.sum_univ_succ] <;> field_simp <;> ring

theorem hinge (diff : p.k ≠ p.c) :
    p.letter 3 = p.beta •
      (Matrix.vecMulVec (p.point p.c) (p.test p.k) +
        p.a^2 • Matrix.vecMulVec (p.point p.k) (p.test p.c)) := by
  have gap := sub_ne_zero.mpr diff
  have reverse := sub_ne_zero.mpr diff.symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [letter,returnMatrix,enter,exitChart,clock,beta,point,test,Matrix.vecMulVec,
      Matrix.mul_apply,Fin.sum_univ_succ,pow_succ] <;> field_simp <;> ring

/-- The square cut has rank two already on its own interface. -/
theorem cut_rank (v : p.v ≠ 0) : (p.enter * p.exitChart).rank = 2 := by
  have full : IsUnit (p.letter 0) := by
    rw [toggle, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    simpa [Matrix.det_fin_two] using v
  have unit : IsUnit (p.exitChart * p.enter) := by
    simpa [letter,returnMatrix] using full
  have sq := Matrix.rank_of_isUnit _ (unit.mul unit)
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc p.enter, Fintype.card_fin] at sq
  refine le_antisymm ((Matrix.rank_mul_le_left _ _).trans ?_) ?_
  · simpa using p.enter.rank_le_card_width
  · exact sq.symm.le.trans ((Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _))

/-- Enumerate exactly the waits other than two. -/
def ordinary (n : Nat) := p.letter (Equiv.swap 0 2 (n+1))

theorem mortal_iff (diff : p.k ≠ p.c) (det : p.h*p.a^2*p.beta ≠ 0) :
    IsMortal (pairGenerator p.clock (p.enter * p.exitChart)) ↔
      ∃ w : List Nat, bridgeScalar (p.point p.c) (p.test p.k) (wordProduct p.ordinary w) = 0 := by
  have full : IsUnit p.clock := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, p.determinant diff]
    exact det
  exact pairGenerator_isMortal_iff_permutedBridge p.clock p.enter p.exitChart
    (Equiv.swap 0 2) (p.point p.c) (p.test p.k) full (by simpa [letter] using p.separator diff)

end Hinge
end MatrixMortality.ReturnHinge
