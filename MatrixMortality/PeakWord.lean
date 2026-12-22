import MatrixMortality.Peak
import Mathlib.Algebra.Field.ZMod

/-!
# A determinant-seven pair that forces an arbitrary word

Read the desired word back from a target reducing to [1:1].
Modulo seven the first letter is visible on the resulting source,
and inverse reading never introduces a common factor.
-/

namespace MatrixMortality.Peak
open PrimitiveResidue
open scoped Matrix

/-- False is the slow letter; true is the fast letter. -/
def letter : Bool → Letter
  | false => !![2, 1; 1, 4]
  | true => !![3, 2; 7, 7]

theorem determinant (a : Bool) : (letter a).det = 7 := by
  cases a <;> norm_num [letter, Matrix.det_fin_two]

/-- Physical action, in time order, before dividing by any content. -/
def push : List Bool → Column → Column
  | [], x => x
  | a :: w, x => push w (letter a *ᵥ x)

/-- Integral inverse reading, in the same word convention as push. -/
def pull : List Bool → Column → Column
  | [], z => z
  | a :: w, z => (letter a).adjugate *ᵥ pull w z

/-- Projective incidence at one exact word. -/
def Hit (x z : Column) (w : List Bool) :=
  ∃ k : ℤ, k ≠ 0 ∧ push w x = k • z

theorem pull_append (u w : List Bool) (z : Column) :
    pull (u ++ w) z = pull u (pull w z) := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.cons_append, pull, ih, pull]

theorem pull_add (w : List Bool) (x z : Column) :
    pull w (x+z) = pull w x + pull w z := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [pull, ih, Matrix.mulVec_add, pull, pull]

theorem pull_scale (w : List Bool) (k : ℤ) (x : Column) :
    pull w (k • x) = k • pull w x := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [pull, ih, Matrix.mulVec_smul, pull]

private theorem push_scale (w : List Bool) (k : ℤ) (x : Column) :
    push w (k • x) = k • push w x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => rw [push, Matrix.mulVec_smul, ih, push]

theorem cancel_step (a : Bool) (z : Column) :
    letter a *ᵥ ((letter a).adjugate *ᵥ z) = (7 : ℤ) • z := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, determinant, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem pull_push (w : List Bool) (x : Column) : pull w (push w x) = (7 : ℤ)^w.length • x := by
  induction w generalizing x with
  | nil => simp [pull, push]
  | cons a w ih =>
    rw [pull, push, ih, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      determinant, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, List.length_cons, pow_succ]

theorem hit (w : List Bool) (z : Column) : Hit (pull w z) z w := by
  refine ⟨7^w.length, by positivity, ?_⟩
  induction w with
  | nil => simp [pull, push]
  | cons a w ih =>
    rw [push, pull, cancel_step, push_scale, ih, smul_smul, List.length_cons, pow_succ']

/-- The line of a primitive column modulo seven in the finite chart. -/
def Ray (r : ZMod 7) (z : Column) :=
  (z 1 : ZMod 7) ≠ 0 ∧ (z 0 : ZMod 7) = r * (z 1 : ZMod 7)

private def code : List Bool → ZMod 7
  | [] => 1
  | false :: _ => 3
  | true :: _ => 4

private theorem visible (w : List Bool) : code w ≠ 2 := by
  cases w with
  | nil => decide
  | cons a w => cases a <;> simp only [code] <;> decide

variable {z : Column}

private theorem read (h : Ray 1 z) (w : List Bool) : Ray (code w) (pull w z) := by
  induction w with
  | nil => exact h
  | cons a w ih =>
    have allowed := visible w
    obtain ⟨live, val⟩ := ih
    have move : ∀ r x y : ZMod 7, r ≠ 2 → y ≠ 0 → x = r*y →
        (-x+2*y ≠ 0 ∧ 4*x-y = 3*(-x+2*y)) ∧
        (-7*x+3*y ≠ 0 ∧ 7*x-2*y = 4*(-7*x+3*y)) := by decide
    have step := move _ _ _ allowed live val
    cases a with
    | false =>
      simpa [Ray, code, pull, letter, Matrix.adjugate_fin_two, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, sub_eq_add_neg] using step.1
    | true =>
      simpa [Ray, code, pull, letter, Matrix.adjugate_fin_two, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, sub_eq_add_neg] using step.2

theorem primitive (p : Primitive z) (h : Ray 1 z) (w : List Bool) : Primitive (pull w z) := by
  induction w with
  | nil => exact p
  | cons a w ih =>
    have fac : content (pull (a :: w) z) ∣ 7 := by
      simpa [pull, Matrix.det_adjugate, determinant] using
        Int.natAbs_dvd_natAbs.mpr (content_dvd_det ih (letter a).adjugate)
    refine ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp fac).resolve_right fun bad => ?_
    obtain ⟨u,eq⟩ := content_dvd (pull (a :: w) z) 1
    exact (read h (a :: w)).1 (by rw [eq, bad]; simp [show (7 : ZMod 7) = 0 by decide])

private def parallel (x y : Column) := x 0 * y 1 = y 0 * x 1

private theorem sameCode {u v : List Bool} (h : Ray 1 z)
    (eq : parallel (pull u z) (pull v z)) : code u = code v := by
  obtain ⟨a,r⟩ := read h u
  obtain ⟨b,s⟩ := read h v
  have cross := congrArg (fun k : ℤ => (k : ZMod 7)) eq
  simp only [Int.cast_mul, r, s] at cross
  rw [mul_assoc, mul_assoc, mul_comm (pull v z 1 : ZMod 7)] at cross
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact mul_right_cancel₀ (mul_ne_zero a b) cross

private theorem strip {x y : Column} (a : Bool)
    (eq : parallel ((letter a).adjugate *ᵥ x) ((letter a).adjugate *ᵥ y)) :
    parallel x y := by
  unfold parallel at eq ⊢
  have e : (7 : ℤ) * (x 0 * y 1) = 7 * (y 0 * x 1) := by
    cases a <;> simp [letter, Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] at eq <;> linear_combination eq
  exact mul_left_cancel₀ (by decide : (7 : ℤ) ≠ 0) e

private theorem unique {u v : List Bool} (h : Ray 1 z)
    (eq : parallel (pull u z) (pull v z)) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v =>
      have same := sameCode h eq
      exfalso
      cases b <;> simp only [code] at same <;> revert same <;> decide
  | cons a u ih =>
    have same := sameCode h eq
    cases v with
    | nil =>
      exfalso
      cases a <;> simp only [code] at same <;> revert same <;> decide
    | cons b v =>
      have ab : a = b := by
        cases a <;> cases b <;> simp only [code] at same <;> revert same <;> decide
      subst b
      exact congrArg (a :: ·) (ih (strip a eq))

/-- The specified word is the only hit, with length and order both unrestricted. -/
theorem forced {u v : List Bool} (h : Ray 1 z) (yes : Hit (pull u z) z v) : v = u := by
  obtain ⟨k,_,eq⟩ := yes
  have cost : (7 : ℤ)^v.length • pull u z = k • pull v z := by
    rw [← pull_push v, eq, pull_scale]
  have row (i) : (7 : ℤ)^v.length * pull u z i = k * pull v z i := congrFun cost i
  refine unique h (mul_left_cancel₀ (by positivity : (7 : ℤ)^v.length ≠ 0) ?_)
  rw [mul_comm (pull v z 0), ← mul_assoc, row, ← mul_assoc, row]
  ring

end MatrixMortality.Peak
