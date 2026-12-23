import MatrixMortality.CuspStation
import MatrixMortality.CuspSpin

/-!
# From integral returns to all rational orbits

The outer words are unimodular up to scale. They steer the two
endpoints into a common primitive residue class. The stationary
bridge makes the final match exact, without taking inverses.
-/

namespace MatrixMortality.Cusp

open scoped Matrix
open PrimitiveResidue ModularGroup PowerSlice ResidueOrbit

variable {ι : Type*} {X : ι → Letter} {n : ℕ} {p q x y k : ℤ} {A : Letter} {u v z : Column}

/-- Positive reachability when neither representative need be primitive. -/
def Path (X : ι → Letter) (u v : Column) : Prop :=
  ∃ w : List ι, ∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ a • (wordProduct X w *ᵥ u) = b • v

theorem Spells.act (word : Spells X A) (u : Column) : Path X u (A *ᵥ u) := by
  obtain ⟨w, a, b, an, bn, eq⟩ := word
  exact ⟨w, a, b, an, bn, by rw [← Matrix.smul_mulVec, eq, Matrix.smul_mulVec]⟩

theorem Path.trans (first : Path X u v) (next : Path X v z) : Path X u z := by
  obtain ⟨s, a, b, an, bn, left⟩ := first
  obtain ⟨t, c, d, cn, dn, right⟩ := next
  refine ⟨t++s, c*a, b*d, mul_ne_zero cn an, mul_ne_zero bn dn, ?_⟩
  rw [wordProduct_append, ← Matrix.mulVec_mulVec, ← smul_smul, ← Matrix.mulVec_smul, left,
    Matrix.mulVec_smul, smul_comm c b, right, smul_smul]

theorem Path.carries (path : Path X u v) (prim : Primitive v) : Carries X u v := by
  obtain ⟨w, a, b, an, bn, eq⟩ := path
  obtain ⟨s, t, st⟩ := (primitive_iff _).mp prim
  let f := wordProduct X w *ᵥ u
  have row (i : Fin 2) : a*f i = b*v i := congrFun eq i
  let j := s*f 0+t*f 1
  have prod : a*j = b := by
    unfold j
    linear_combination s * row 0 + t * row 1 + b * st
  refine ⟨w, j, right_ne_zero_of_mul (prod ▸ bn), ?_⟩
  funext i
  change f i = j * v i
  exact mul_left_cancel₀ an (by rw [← mul_assoc, prod, row])

private theorem realize (pos : Spells X (T : Letter)) (letter : Spells X (turn n))
    (raw : Run n p q x y) : ∃ A : Letter, Spells X A ∧ A *ᵥ ![p,q] = ![x,y] := by
  induction raw with
  | start => exact ⟨1, Spells.one X, Matrix.one_mulVec _⟩
  | @shift a b _ ih =>
    obtain ⟨A, word, act⟩ := ih
    refine ⟨_, pos.mul word, ?_⟩
    rw [← Matrix.mulVec_mulVec, act]
    funext i
    fin_cases i <;> simp [coe_T, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  | @turn a b _ ih =>
    obtain ⟨A, word, act⟩ := ih
    refine ⟨_, letter.mul word, ?_⟩
    rw [← Matrix.mulVec_mulVec, act]
    funext i
    fin_cases i <;> simp [turn, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem Hit.path (pos : Spells X (T : Letter)) (letter : Spells X (turn n))
    (hit : Hit n (u 0) (u 1) (v 0) (v 1)) : Path X u v := by
  obtain ⟨a, b, an, bn, raw⟩ := hit
  obtain ⟨A, ⟨w, c, d, cn, dn, eq⟩, act⟩ := realize pos letter raw
  have col (k : ℤ) (u : Column) : ![k*u 0, k*u 1] = k • u := by
    funext i
    fin_cases i <;> rfl
  have scaled : a • (A *ᵥ u) = b • v := by
    simpa only [col, Matrix.mulVec_smul] using act
  refine ⟨w, a*c, d*b, mul_ne_zero an cn, mul_ne_zero dn bn, ?_⟩
  rw [← smul_smul, ← Matrix.smul_mulVec, eq, Matrix.smul_mulVec, smul_comm a d, scaled,
    smul_smul]

private theorem orient (growth : 1 < n) (prim : Primitive u) (tag : u 1 ≡ 1 [ZMOD (n : ℤ)]) :
    ∃ a : ℤ, a ≠ 0 ∧ Station n 1 (a*u 0) (u 1).natAbs ∧
      ((u 1).natAbs : ℤ) = a*u 1 ∧ (a = 1 ∨ a = -1) := by
  have unit := coprimeOfMod tag.symm isCoprime_one_left
  have live : u 1 ≠ 0 := by
    intro eq
    have small : (n : ℤ) ∣ 1 := by simpa [eq] using Int.modEq_iff_dvd.mp tag
    have := Nat.eq_one_of_dvd_one (show n ∣ 1 by exact_mod_cast small)
    omega
  have cop := (primitive_iff _).mp prim
  have pos := Int.natAbs_pos.mpr live
  have slot (x y : ℤ) : x ≡ y [ZMOD ((1 : ℕ) : ℤ)] :=
    Int.modEq_iff_dvd.mpr (by simp)
  rw [Int.natCast_natAbs]
  rcases le_total 0 (u 1) with nonneg | nonpos
  · refine ⟨1, one_ne_zero, ⟨pos, ?_, slot _ _, ?_⟩,
      by rw [abs_of_nonneg nonneg, one_mul], .inl rfl⟩
    · simpa [abs_of_nonneg nonneg] using unit
    · simpa [abs_of_nonneg nonneg] using cop
  · refine ⟨-1, by decide, ⟨pos, ?_, slot _ _, ?_⟩, by rw [abs_of_nonpos nonpos, neg_one_mul],
      .inr rfl⟩
    · simpa [abs_of_nonpos nonpos] using unit.neg_left
    · simpa [abs_of_nonpos nonpos] using cop.neg_left.neg_right

theorem unitBridge (sieve : SquareSieve) (growth : 1 < n) (ps : Primitive u) (pt : Primitive v)
    (left : u 1 ≡ 1 [ZMOD (n : ℤ)]) (right : v 1 ≡ 1 [ZMOD (n : ℤ)]) :
    Hit n (u 0) (u 1) (v 0) (v 1) := by
  obtain ⟨a, an, start, au, sa⟩ := orient growth ps left
  obtain ⟨b, bn, finish, bv, sb⟩ := orient growth pt right
  have same := right.trans left.symm
  have tag : ((v 1).natAbs : ℤ) ≡ (u 1).natAbs [ZMOD (n : ℤ)*((1 : ℕ) : ℤ)] ∨
      ((v 1).natAbs : ℤ) ≡ -((u 1).natAbs : ℤ) [ZMOD (n : ℤ)*((1 : ℕ) : ℤ)] := by
    rw [au, bv]
    rcases sa with rfl | rfl
    · rcases sb with rfl | rfl
      · exact .inl (by simpa using same)
      · exact .inr (by simpa using same.neg)
    · rcases sb with rfl | rfl
      · exact .inr (by simpa using same)
      · exact .inl (by simpa using same.neg)
  have hit := stationary sieve (by simpa using growth) isCoprime_one_right start finish tag
  refine Hit.rescale (i := a) (j := b) ?_ an bn
  simpa only [Nat.cast_one, mul_one, one_mul, au, bv] using hit

/-- Under the return condition two positive spellings suffice
for transitivity, regardless of all other words. -/
theorem transitive (sieve : SquareSieve) (growth : 1 < n)
    (nz : ∀ i, (X i).det ≠ 0) (returns : Returns X)
    (pos : Spells X (T : Letter)) (letter : Spells X (turn n))
    (ps : Primitive u) (pt : Primitive v) : Carries X u v := by
  have nn : (n : ℤ) ≠ 0 := by omega
  have full := fun A : Letter => modular nz returns pos nn letter (A := A)
  obtain ⟨A, first, pu, au⟩ := (land full ps nn).1
  obtain ⟨B, last, det, pv, bv⟩ := (land full pt nn).2
  have cross := unitBridge sieve growth pu pv au bv
  have tail : Path X (B *ᵥ v) v := by
    have back := last.act (B *ᵥ v)
    simpa only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, det, one_smul,
      Matrix.one_mulVec] using back
  exact (((first.act u).trans (cross.path pos letter)).trans tail).carries pt

end MatrixMortality.Cusp
