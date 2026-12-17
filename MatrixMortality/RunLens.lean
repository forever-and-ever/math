import MatrixMortality.RunPair

/-!
# Reading the two letters in a common chart
-/

namespace MatrixMortality.RunBarrier

open Polynomial
open scoped Matrix Polynomial

noncomputable section

namespace Pair

/-- The column (x−193,3) maps to the code (2x−26,x+14). -/
def lens : Plate ℤ := !![2,120;1,69]

theorem lens_port (n : ℕ) : lens *ᵥ ![load n - 193, 3] = port n := by
  funext i
  fin_cases i <;> simp [lens, port, col, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Integral representatives of A and B in the register chart. -/
def design (b : Bool) : Sheet :=
  if b then !![75, 5328; -1, -72] else !![-2, -198; 0, 1]

theorem design_stroke (b : Bool) : Stroke (design b) := by
  cases b
  · refine .inl ⟨⟨-2,0,by decide,?_⟩, !![-2,-66;0,1], ?_⟩
    · norm_num [design, Matrix.det_fin_two]
    · refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> norm_num [design, lattice, atOne_cell,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  · refine .inr ⟨⟨⟨-8,0,by decide,?_⟩, !![25,592;-1,-24], ?_⟩,?_⟩
    · norm_num [design, Matrix.det_fin_two]
    · refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> norm_num [design, lattice, atOne_cell,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    · simp [design,atOne_cell]

/-- Common substitution for a program repeated at time n. -/
def turn (n : ℕ) : ℤ := (-2)^n

/-- Evaluate all four entries at the common substitution. -/
def project (n : ℕ) : Sheet →+* Plate ℤ := (evalRingHom (turn n)).mapMatrix

theorem project_cell (n : ℕ) (M : Sheet) (i j : Fin 2) :
    project n M i j = eval (turn n) (M i j) := rfl

theorem design_read (n : ℕ) (b : Bool) :
    ∃ u v : ℤ, u ≠ 0 ∧ v ≠ 0 ∧
      u • (letter b * lens) = v • (lens * project n (design b)) := by
  cases b
  · refine ⟨1,-2,one_ne_zero,by decide,?_⟩
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> norm_num [letter, lens, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.vecMul, dotProduct, project_cell, design]
  · refine ⟨3,1,by decide,one_ne_zero,?_⟩
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> norm_num [letter, lens, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.vecMul, dotProduct, project_cell, design]

end Pair

end

end MatrixMortality.RunBarrier
