import MatrixMortality.RunLens

/-!
# Polynomial substitutions for powers of split blocks
-/

namespace MatrixMortality.RunBarrier

open Polynomial
open scoped Matrix Polynomial

noncomputable section

namespace Pair

/-- Affine dilation about c with multiplier a. -/
def shift {R : Type} [CommRing R] (c a : R) : Plate R := !![a, (1-a)*c; 0, 1]

theorem shift_mul (c a b : ℤ) : shift c a * shift c b = shift c (a*b) := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [shift, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- A split block with multiplier a nonnegative power of −2 in the chart. -/
structure Drum where
  /-- The actual letters of the period. -/
  word : List Bool
  /-- Exponent of −2 in the multiplier. -/
  stride : ℕ
  /-- Fixed coordinate in the chart given by the lens. -/
  center : ℤ
  /-- Scalar relating the two homogeneous representatives. -/
  scale : ℤ
  nz : scale ≠ 0
  action : spell word * lens = scale • (lens * shift center (turn stride))

/-- A single A gives stride one. -/
def tick : Drum := ⟨[false],1,-66,-2,by decide,by decide⟩
/-- BBAB gives stride two. -/
def swing : Drum := ⟨[true,true,false,true],2,-63,32,by decide,by decide⟩
/-- Prefixing A gives stride three. -/
def forward : Drum := ⟨blank,3,-64,-64,by decide,by decide⟩
/-- Suffixing A gives stride three with a different center. -/
def backward : Drum := ⟨[true,true,false,true] ++ [false],3,-67,-64,by decide,by decide⟩

/-- The action with one common indeterminate for all powers. -/
def Drum.paper (d : Drum) : Sheet := shift (C d.center) (X^d.stride)

theorem Drum.stroke (d : Drum) : Stroke d.paper := by
  refine .inl ⟨⟨1,d.stride,by simp,?_⟩, 1, ?_⟩
  · simp [paper, shift, Matrix.det_fin_two]
  · have eq : atOne d.paper = 1 := by
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [atOne_cell, paper, shift]
    simp [eq]

/-- Concatenate n copies in matrix order. -/
def Drum.repeatWord (d : Drum) (n : ℕ) := (List.replicate n d.word).flatten

theorem Drum.spin (d : Drum) (n : ℕ) :
    spell (d.repeatWord n) * lens =
      d.scale^n • (lens * shift d.center (turn n ^ d.stride)) := by
  induction n with
  | zero =>
    have id : shift d.center (1 : ℤ) = 1 := by
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [shift]
    simp [repeatWord, spell, turn, id]
  | succ n ih =>
    have rep : d.repeatWord (n+1) = d.word ++ d.repeatWord n := by
      simp [repeatWord, List.replicate_succ]
    have rot : turn (n+1) ^ d.stride = turn d.stride * turn n ^ d.stride := by
      rw [turn, turn, turn, pow_succ', mul_pow]
    rw [rep, spell_append, Matrix.mul_assoc, ih, Matrix.mul_smul, ← Matrix.mul_assoc, d.action,
      Matrix.smul_mul, Matrix.mul_assoc, shift_mul, smul_smul, pow_succ, rot]

theorem Drum.projected (d : Drum) (n : ℕ) :
    spell (d.repeatWord n) * lens = d.scale^n • (lens * project n d.paper) := by
  have eq : project n d.paper = shift d.center (turn n ^ d.stride) := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [project_cell, paper, shift]
  rw [eq, d.spin]

end Pair

end

end MatrixMortality.RunBarrier
