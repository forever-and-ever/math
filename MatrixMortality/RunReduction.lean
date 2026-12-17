import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# Reduction of two by two polynomial matrices at three

Work over integer polynomials. Reduction retains the indeterminate.
Specialization sets it to one.
-/

namespace MatrixMortality.RunBarrier

open Polynomial
open scoped Matrix Polynomial

noncomputable section

/-- Residue field for both lattices. -/
abbrev Ink := ZMod 3
/-- Square matrices on two coordinates. -/
abbrev Plate (R : Type) := Matrix (Fin 2) (Fin 2) R
/-- An integer polynomial representative of a family of products. -/
abbrev Sheet := Plate ℤ[X]

/-- Coefficientwise reduction of an integer polynomial. -/
def tint : ℤ[X] →+* Ink[X] := mapRingHom (Int.castRingHom Ink)

/-- Coefficientwise reduction of a polynomial matrix. -/
def red : Sheet →+* Plate Ink[X] := tint.mapMatrix

/-- The constant product left when all variable powers disappear. -/
def atOne : Sheet →+* Plate ℤ := (evalRingHom 1).mapMatrix

variable {M N : Sheet} {i j : Fin 2} {f : ℤ[X]}

theorem red_cell (M : Sheet) (i j : Fin 2) : red M i j = tint (M i j) := rfl

theorem atOne_cell (M : Sheet) (i j : Fin 2) : atOne M i j = eval 1 (M i j) := rfl

theorem tint_const (a : ℤ) : tint (C a) = C (a : Ink) := Polynomial.map_C _

theorem tint_X : tint X = X := Polynomial.map_X _

theorem tint_three : tint 3 = 0 := by
  rw [map_ofNat]
  have eq := congrArg (C : Ink →+* Ink[X]) (by decide : (3 : Ink) = 0)
  simpa only [map_ofNat, map_zero] using eq

theorem tint_atOne (f : ℤ[X]) : eval 1 (tint f) = ((eval 1 f : ℤ) : Ink) := by
  change eval 1 (f.map (Int.castRingHom Ink)) = _
  rw [eval_map, ← map_one (Int.castRingHom Ink), eval₂_hom]
  rfl

theorem three_dvd (h : tint f = 0) : (3 : ℤ[X]) ∣ f := by
  rw [show (3 : ℤ[X]) = C (3 : ℤ) by simp, C_dvd_iff_dvd_coeff]
  intro k
  have hk := congrArg (fun p : Ink[X] => p.coeff k) h
  change (f.map (Int.castRingHom Ink)).coeff k = (0 : Ink[X]).coeff k at hk
  rw [coeff_map, coeff_zero] at hk
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hk

theorem split_three (h : red M = 0) : ∃ N : Sheet, M = (3 : ℤ[X]) • N := by
  have each (i j : Fin 2) : (3 : ℤ[X]) ∣ M i j := by
    refine three_dvd ?_
    rw [← red_cell, h]
    rfl
  choose N hn using each
  exact ⟨N, Matrix.ext hn⟩

theorem cancel_scale {R : Type} [CommRing R] [IsDomain R] {d : R} (nd : d ≠ 0)
    {M N : Plate R} (eq : d • M = d • N) : M = N :=
  Matrix.ext fun _ _ => mul_left_cancel₀ nd (congrFun (congrFun eq _) _)

theorem red_det (M : Sheet) : (red M).det = tint M.det := (tint.map_det M).symm

theorem red_scalar (d : ℤ[X]) (M : Sheet) : red (d • M) = tint d • red M := by
  refine Matrix.ext fun i j => ?_
  rw [red_cell, Matrix.smul_apply, Matrix.smul_apply, red_cell]
  exact map_mul tint _ _

theorem eval_scalar (n : ℕ) (M : Sheet) :
    atOne (((3 : ℤ[X]) ^ n) • M) = ((3 : ℤ) ^ n) • atOne M := by
  refine Matrix.ext fun i j => ?_
  rw [atOne_cell, Matrix.smul_apply, Matrix.smul_apply, atOne_cell, smul_eq_mul, smul_eq_mul,
    eval_mul, eval_pow]
  simp

end

end MatrixMortality.RunBarrier
