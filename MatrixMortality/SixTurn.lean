import MatrixMortality.TorsionFold

/-!
# Marked returns in the sixfold rotation

At a marked input and output, the rotation turns an affine hit into
an affine map of reciprocal slope times a ratio of two norms.
-/

namespace MatrixMortality.SixTurn

open scoped Matrix
open TorsionFold

local notation "Plate" => CongruenceBlindOrbit.Square₂ ℚ

/-- A turn taking infinity to h, in the chart y = 2x+1. -/
def turn (h : ℚ) : Plate := !![h,-3; 1,h]

/-- Affine map with slope a and offset b. -/
def line (a b : ℚ) : Plate := !![a,b; 0,1]

/-- Put a marked hit between two turns. The same formula applies
when one of the ends is zero. -/
theorem splice {h k a b : ℚ} (nz : a ≠ 0) (hit : a*h+b = k) :
    let r := (k^2+3)/(a*(h^2+3))
    turn (-k) * line a b * turn h = (-(a*(h^2+3))) • line r (r*h-k) := by
  have den : h^2+3 ≠ 0 := by positivity
  have off : b = k-a*h := by linarith only [hit]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [line, turn, off, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

/-- First affine control in the y chart. -/
def first (v z : ℚ) : ℚ := v*(z+1)

/-- Control obtained using two powers of the rotation. -/
def second (v z : ℚ) : ℚ := (3/(4*v))*(z-1)

/-- A marked return with one excess first letter. -/
theorem family {v : ℚ} (nz : v ≠ 0) (n : ℕ)
    (address : (4-2*(3/4:ℚ)^n)*v = 4-3*(3/4:ℚ)^n) :
    (first v ∘ second v)^[n] (first v 1) = 1 := by
  have orbit (m : ℕ) :
      (first v ∘ second v)^[m] (first v 1) = 4*v-3+(3-2*v)*(3/4:ℚ)^m := by
    induction m with
    | zero => simp [first]; ring
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, Function.comp_apply, first, second, pow_succ]
      field_simp
      ring
  rw [orbit]
  linear_combination address

/-- At 4/5 a three-letter word fixes the mark −3. -/
theorem positive : second (4/5) (first (4/5) (second (4/5) (-3))) = -3 := by
  norm_num [first, second]

/-- At −4/5 a four-letter word interleaved with turns has order six
projectively. Use the original x chart and integral representatives. -/
theorem negative :
    let A : Plate := !![-8,-13; 0,10]
    let W := A*A*six^3*A*six^2*A*six^4
    W^6 = ((-51840:ℚ)^6 * (-27000000)) • (1 : Plate) := by
  let H : Plate := !![5,-7; 25,25]
  let A : Plate := !![-8,-13; 0,10]
  have word : A*A*six^3*A*six^2*A*six^4 = (-51840:ℚ) • H := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [H,A,six,pow_succ,Matrix.mul_apply,Fin.sum_univ_two]
  have order : H^6 = (-27000000:ℚ) • (1 : Plate) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [H,pow_succ,Matrix.mul_apply,Fin.sum_univ_two]
  change (A*A*six^3*A*six^2*A*six^4)^6 = _
  rw [word, smul_pow, order, smul_smul]

end MatrixMortality.SixTurn
