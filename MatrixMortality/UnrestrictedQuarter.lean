import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import MatrixMortality.ResidueOrbit

/-!
# The unrestricted translation and reciprocal

The pair `z ↦ z + 1`, `z ↦ -N/z` realizes all integral determinant-one
matrices up to scale. With `N/z` in place of `-N/z` this still holds
modulo every positive level after normalization, although no positive
point can reach a negative point.
-/

set_option autoImplicit false

namespace MatrixMortality.ResidueOrbit

open scoped Matrix
open PrimitiveResidue ModularGroup

/-- Translation and a reciprocal with a signed integral numerator.
Clearing denominators of the controlled pair gives `a = -p²`. -/
def reciprocal (a : ℤ) : Bool → Letter
  | false => !![1, 1; 0, 1]
  | true => !![0, a; 1, 0]

theorem reciprocal_nz {a : ℤ} (nz : a ≠ 0) (i : Bool) : (reciprocal a i).det ≠ 0 := by
  cases i <;> simp [reciprocal, Matrix.det_fin_two, nz]

private def spin (d : ℤ) : Letter := !![-1-d, -2-d; -d, -1-d]

private theorem spin_det (d : ℤ) : (spin d).det = 1 := by
  simp [spin, Matrix.det_fin_two]
  ring

private theorem rotate (a d : ℤ) (n : ℕ) (count : (n : ℤ) = a * d) :
    wordProduct (reciprocal a) ([false, true] ++ List.replicate n false ++ [true, false]) =
      (-a) • spin d := by
  have power : wordProduct (reciprocal a) (List.replicate n false) = !![1, (n : ℤ); 0, 1] := by
    have h := coe_T_zpow (n : ℤ)
    rw [zpow_natCast, Matrix.SpecialLinearGroup.coe_pow] at h
    simpa only [wordProduct, List.map_replicate, List.prod_replicate, reciprocal, coe_T] using h
  rw [wordProduct_append, wordProduct_append, power, count]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reciprocal, spin] <;> ring

private def reduce (m : ℕ) : Letter →+* Square (Fin 2) (ZMod m) :=
  (Int.castRingHom (ZMod m)).mapMatrix

private theorem spin_mod {m : ℕ} {d : ℤ} (h : (d : ZMod m) = -1) :
    reduce m (spin d) = reduce m (S : Letter) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reduce, spin, h]
  ring

/-- Level zero requests equality rather than a finite residue test. -/
private theorem imitate {m : ℕ} {a d : ℤ} {n : ℕ} (nz : a ≠ 0)
    (count : (n : ℤ) = a * d) (modular : (d : ZMod m) = -1)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ∃ B : Letter, B.det = 1 ∧ reduce m B = reduce m (g : Letter) ∧
      ∃ w : List Bool, ∃ k : ℤ, k ≠ 0 ∧ wordProduct (reciprocal a) w = k • B := by
  induction g using (FixedDetMatrices.induction_on one_ne_zero) with
  | h0 A c x _ b =>
    rw [FixedDetMatrices.reps_one_id A c x b]
    exact ⟨1, Matrix.det_one, rfl, [], 1, one_ne_zero, by simp⟩
  | hS A ih =>
    obtain ⟨B, det, same, w, k, ne, spelled⟩ := ih
    refine ⟨spin d * B, by rw [Matrix.det_mul, spin_det, det, mul_one], ?_,
      ([false, true] ++ List.replicate n false ++ [true, false]) ++ w, -a * k,
      mul_ne_zero (neg_ne_zero.mpr nz) ne, ?_⟩
    · change _ = reduce m ((S : Letter) * A.1)
      rw [map_mul, map_mul, spin_mod modular, same]
    · rw [wordProduct_append, rotate a d n count, spelled,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  | hT A ih =>
    obtain ⟨B, det, same, w, k, ne, spelled⟩ := ih
    refine ⟨(T : Letter) * B, by rw [Matrix.det_mul, T.property, det, mul_one], ?_,
      false :: w, k, ne, ?_⟩
    · change _ = reduce m ((T : Letter) * A.1)
      rw [map_mul, map_mul, same]
    · rw [wordProduct_cons, spelled, Matrix.mul_smul]
      rfl

/-- The unrestricted negative reciprocal pair realizes every element of
the modular group, not merely the translations used as queries. -/
theorem quarter_covers {N : ℕ} (pos : 0 < N) : Covers (reciprocal (-N)) 1 := by
  intro A det _
  have nz : -(N : ℤ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast pos.ne')
  obtain ⟨B, _, same, spelled⟩ := imitate (m := 0) (d := -1) (n := N) nz
    (by simp) (by simp) ⟨A, det⟩
  have eq : B = A := by
    ext i j
    have h : (B i j : ZMod 0) = (A i j : ZMod 0) := congrFun (congrFun same i) j
    simpa [ZMod.intCast_eq_intCast_iff] using h
  exact eq ▸ spelled

theorem quarter_transitive {N : ℕ} (pos : 0 < N) {s t : Column}
    (ps : Primitive s) (pt : Primitive t) : Carries (reciprocal (-N)) s t :=
  (quarter_covers pos).joins ps pt (Subsingleton.elim _ _)

theorem quarter_mortal {N : ℕ} (pos : 0 < N) {s t : Column}
    (ps : Primitive s) (pt : Primitive t) :
    IsMortal (separatedGenerator (separator s t) (rational (reciprocal (-N)))) :=
  (quarter_transitive pos ps pt).mortal

/-- Reversing the sign preserves every positive-level answer, even at
primes dividing the numerator of the reciprocal. -/
theorem mirror_passes {N : ℕ} (pos : 0 < N) (m : ℕ) [NeZero m] {s t : Column}
    (ps : Primitive s) (pt : Primitive t) :
    test (reciprocal N) (reciprocal_nz (by exact_mod_cast pos.ne')) m s t = true := by
  have nz : (N : ℤ) ≠ 0 := by exact_mod_cast pos.ne'
  have count : ((N * (m - 1) : ℕ) : ℤ) = N * ((m : ℤ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (NeZero.pos m), Nat.cast_one]
  obtain ⟨A, det, _, send⟩ := connector (m := 1) ps pt (Subsingleton.elim _ _)
  obtain ⟨B, detB, same, w, k, ne, spelled⟩ := imitate (m := m) nz count
    (by simp) ⟨A, det⟩
  have target : color m (B *ᵥ s) = color m t := by
    let f := Int.castRingHom (ZMod m)
    funext i
    change f ((B *ᵥ s) i) = f (t i)
    change B.map f = A.map f at same
    rw [← send, f.map_mulVec, f.map_mulVec, same]
  have primitive : Primitive (B *ᵥ s) :=
    (primitive_iff _).mpr (((primitive_iff s).mp ps).mulVecSL ⟨B, detB⟩)
  have path : Carries (reciprocal N) s (B *ᵥ s) :=
    ⟨w, k, ne, by rw [spelled, Matrix.smul_mulVec]⟩
  have yes := (test_eq_true (m := m) (reciprocal_nz nz)).mp
    (test_of_mortal _ ps primitive path.mortal)
  have neg : color m (-(B *ᵥ s)) = color m (-t) := by
    funext i
    simpa [color] using congrArg Neg.neg (congrFun target i)
  rw [test_eq_true]
  simpa only [Pass, target, neg] using yes

/-- In spite of the finite tests, the positive reciprocal pair cannot
take any strictly positive column to a line of negative slope. -/
theorem mirror_immortal {N : ℕ} (pos : 0 < N) {s t : Column}
    (x : 0 < s 0) (y : 0 < s 1) (a : t 0 < 0) (b : 0 < t 1) :
    ¬ IsMortal (separatedGenerator (separator s t) (rational (reciprocal N))) := by
  have both (w : List Bool) :
      0 < (wordProduct (reciprocal N) w *ᵥ s) 0 ∧ 0 < (wordProduct (reciprocal N) w *ᵥ s) 1 := by
    induction w with
    | nil => simpa using And.intro x y
    | cons i w ih =>
      rw [wordProduct_cons, ← Matrix.mulVec_mulVec]
      cases i
      · simpa [reciprocal, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
          And.intro (add_pos ih.1 ih.2) ih.2
      · have p : (0 : ℤ) < N := by exact_mod_cast pos
        simpa [reciprocal, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
          And.intro (mul_pos p ih.2) ih.1
  intro hit
  obtain ⟨w, eq⟩ := (mortal_iff_cross _ _ _).mp hit
  have h := both w
  exact (ne_of_gt (lt_trans (mul_neg_of_neg_of_pos a h.2) (mul_pos h.1 b))) eq

end MatrixMortality.ResidueOrbit
