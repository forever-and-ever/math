import MatrixMortality.LocalHits

/-!
# A trip paired with its reversal

The additive commutator intertwines each letter with its adjugate.
Take a trip from a line to its image under this commutator and a
trip back. Reverse the letters in each leg separately, retaining
the order of the two legs. Together the two round trips fix the
initial line with multiplier one.
-/

namespace MatrixMortality.ReturnMirror

open LocalHits
open scoped Matrix

/-- The reversing matrix for a binary alphabet. -/
def mirror (f : Bool → Plane) := f false * f true - f true * f false

private theorem reflect (f : Bool → Plane) (i : Bool) :
    f i * mirror f = mirror f * (f i).adjugate := by
  ext r c
  cases i <;> fin_cases r <;> fin_cases c <;>
    simp [mirror, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two] <;> ring

/-- A nonsingular mirror is a projective involution. -/
theorem square (f : Bool → Plane) :
    mirror f * mirror f = (-(mirror f).det) • (1 : Plane) := by
  have opposite : (mirror f).adjugate = -mirror f := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [mirror, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [neg_smul, ← Matrix.adjugate_mul, opposite, neg_mul, neg_neg]

/-- Reverse the word without introducing inverse letters. -/
theorem reverse (f : Bool → Plane) (w : List Bool) :
    (w.reverse.map f).prod * mirror f = mirror f * (w.map f).prod.adjugate := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_cons, List.prod_cons,
      List.map_nil, List.prod_nil, mul_one, Matrix.adjugate_mul_distrib]
    rw [mul_assoc, reflect, ← mul_assoc, ih, mul_assoc]

private theorem leg {J A B : Plane} (paired : B * J = J * A.adjugate) (v : Column) :
    B *ᵥ J *ᵥ A *ᵥ v = A.det • (J *ᵥ v) := by
  rw [Matrix.mulVec_mulVec (A *ᵥ v), paired, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec v A.adjugate A, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_smul]

/-- The combined word acts on v by the product of the determinants;
its determinant is the square of that scalar. -/
theorem paired {J A B R S : Plane} {v : Column} {x y t : ℚ} (unit : t ≠ 0)
    (turn : J * J = t • (1 : Plane)) (outward : A *ᵥ v = x • (J *ᵥ v))
    (home : B *ᵥ J *ᵥ v = y • v) (first : R * J = J * A.adjugate)
    (second : S * J = J * B.adjugate) (dr : R.det = A.det) (ds : S.det = B.det) :
    (S * R * B * A) *ᵥ v = (A.det * B.det) • v ∧
      (S * R * B * A).det = (A.det * B.det)^2 := by
  have left : t • (x • (R *ᵥ v)) = A.det • (J *ᵥ v) := by
    have act := leg first v
    rw [outward, Matrix.mulVec_smul, Matrix.mulVec_mulVec, turn, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_comm x] at act
    exact act
  have right : y • (S *ᵥ J *ᵥ v) = B.det • t • v := by
    have act := leg second (J *ᵥ v)
    rw [home, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec v J J, turn,
      Matrix.smul_mulVec, Matrix.one_mulVec] at act
    exact act
  constructor
  · refine smul_right_injective Column unit ?_
    change t • ((S * R * B * A) *ᵥ v) = t • (A.det * B.det) • v
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, outward,
      Matrix.mulVec_smul, home, smul_comm x y, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, smul_comm t y, ← Matrix.mulVec_smul, left,
      Matrix.mulVec_smul, smul_comm y, right, mul_smul, smul_comm t A.det, smul_comm t B.det]
  · simp only [Matrix.det_mul, dr, ds]
    ring

end MatrixMortality.ReturnMirror
