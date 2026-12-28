import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Multiplication in Farey coordinates

The two denominators around a grid point form a primitive column.
Passing to a digit of a larger base relates the new column to the
old one by a nonnegative integral matrix of prescribed determinant.
One of its columns stays bounded, even next to a short denominator.
-/

namespace MatrixMortality.FareyTurn

open scoped Matrix

/-- Neighbouring fractions a/b and c/d in increasing order. -/
structure Cell where
  /-- Left numerator. -/
  a : ℤ
  /-- Left denominator. -/
  b : ℤ
  /-- Right numerator. -/
  c : ℤ
  /-- Right denominator. -/
  d : ℤ
  left : 0 < b
  right : 0 < d
  unit : b*c - a*d = 1

/-- Both denominators fit but their sum does not. -/
def Cell.atOrder (f : Cell) (n : ℤ) : Prop :=
  f.b ≤ n ∧ f.d ≤ n ∧ n < f.b + f.d

/-- Half-open interval membership for x/q with positive q. -/
def Cell.brackets (f : Cell) (x q : ℤ) : Prop :=
  f.a*q ≤ f.b*x ∧ f.d*x < f.c*q

/-- The direction attached to an interval. -/
def Cell.column (f : Cell) : Fin 2 → ℤ := ![f.b, f.d]

variable {f g : Cell} {x q n k j : ℤ}

private theorem outside (order : f.atOrder n) {a b : ℤ} (fit : b ≤ n) :
    f.b*a ≤ f.a*b ∨ f.c*b ≤ f.d*a := by
  by_contra! inner
  have l : 1 ≤ f.b*a - f.a*b := by omega
  have r : 1 ≤ f.c*b - f.d*a := by omega
  have count : f.b+f.d ≤ b := by
    have x := mul_le_mul_of_nonneg_left l f.right.le
    have y := mul_le_mul_of_nonneg_left r f.left.le
    linear_combination x + y + b * f.unit
  exact (order.2.2.not_ge (count.trans fit))

private theorem lower (order : f.atOrder n) (point : f.brackets x q) (pos : 0 < q)
    {a b : ℤ} (hb : 0 < b) (fit : b ≤ n) (low : a*q ≤ b*x) :
    f.b*a ≤ f.a*b ∧ f.d*a ≤ f.c*b := by
  have strict : f.d*a < f.c*b := by
    refine (mul_lt_mul_iff_left₀ pos).mp ?_
    have hd := f.right
    linear_combination f.d * low + b * point.2
  exact ⟨(outside order fit).resolve_right strict.not_ge, strict.le⟩

private theorem upper (order : f.atOrder n) (point : f.brackets x q) (pos : 0 < q)
    {a b : ℤ} (hb : 0 < b) (fit : b ≤ n) (high : b*x < a*q) :
    f.a*b ≤ f.b*a ∧ f.c*b ≤ f.d*a := by
  have strict : f.a*b < f.b*a := by
    refine (mul_lt_mul_iff_left₀ pos).mp ?_
    have hf := f.left
    linear_combination b * point.1 + f.b * high
  exact ⟨strict.le, (outside order fit).resolve_left strict.not_ge⟩

/-- Compare orders Dn and n while taking a base-k digit. For ordinary
refinement k = 1 and j = 0. Both comparisons give a bounded column. -/
theorem change {D : ℤ} (pos : 0 < q) (scale : 0 < k) (bound : k ≤ D)
    (outer : f.atOrder (D*n))
    (inner : g.atOrder n) (source : f.brackets x q)
    (target : g.brackets (k*x-j*q) q) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ, M.det = k ∧ (∀ i l, 0 ≤ M i l) ∧
      M *ᵥ g.column = f.column ∧ ∃ l, ∀ i, M i l ≤ 2*D := by
  let a := g.a + j*g.b
  let c := g.c + j*g.d
  have lo := lower outer source pos (mul_pos scale g.left)
    (mul_le_mul bound inner.1 g.left.le (scale.trans_le bound).le)
    (a := a) (by unfold a; linear_combination target.1)
  have hi := upper outer source pos (mul_pos scale g.right)
    (mul_le_mul bound inner.2.1 g.right.le (scale.trans_le bound).le)
    (a := c) (by unfold c; linear_combination target.2)
  let M := !![f.b*c - f.a*(k*g.d), f.a*(k*g.b) - f.b*a;
             f.d*c - f.c*(k*g.d), f.c*(k*g.b) - f.d*a]
  have unit : g.b*c - a*g.d = 1 := by unfold a c; linear_combination g.unit
  have det : M.det = k := by
    simp only [M, Matrix.det_fin_two_of]
    linear_combination k*(g.b*c-a*g.d) * f.unit + k * unit
  have action : M *ᵥ g.column = f.column := by
    funext i
    fin_cases i
    · simp [Matrix.mulVec, M, Cell.column]
      linear_combination f.b * unit
    · simp [Matrix.mulVec, M, Cell.column]
      linear_combination f.d * unit
  have nn (i l : Fin 2) : 0 ≤ M i l := by
    fin_cases i <;> fin_cases l
    · exact sub_nonneg.mpr hi.1
    · exact sub_nonneg.mpr lo.1
    · exact sub_nonneg.mpr hi.2
    · exact sub_nonneg.mpr lo.2
  refine ⟨M,det,nn,action,?_⟩
  have large : ∃ l, n < 2*g.column l := by
    have room := inner.2.2
    rcases lt_or_ge g.b g.d with side | side
    · exact ⟨1, show n < 2*g.d by omega⟩
    · exact ⟨0, show n < 2*g.b by omega⟩
  obtain ⟨l,big⟩ := large
  refine ⟨l,fun i => ?_⟩
  have gpos (r : Fin 2) : 0 < g.column r := by
    fin_cases r
    · exact g.left
    · exact g.right
  have fit : f.column i ≤ D*n := by
    fin_cases i
    · exact outer.1
    · exact outer.2.1
  have entry : M i l * g.column l ≤ D*n :=
    (Finset.single_le_sum (s := Finset.univ) (f := fun r => M i r * g.column r)
      (fun r _ => mul_nonneg (nn i r) (gpos r).le) (Finset.mem_univ l)).trans
      ((congrFun action i).trans_le fit)
  exact (mul_le_mul_iff_left₀ (gpos l)).mp
    (entry.trans (by rw [mul_assoc, mul_left_comm]; exact
      mul_le_mul_of_nonneg_left big.le (scale.trans_le bound).le))

open Finset

private theorem spacing (s : Finset ℤ) (live : s.Nonempty) :
    (s.card : ℤ) ≤ s.max' live + 1 - s.min' live := by
  have inside : s ⊆ Icc (s.min' live) (s.max' live) :=
    fun x hx => mem_Icc.mpr ⟨min'_le s x hx, le_max' s x hx⟩
  have count := card_le_card inside
  rw [Int.card_Icc] at count
  have room := min'_le s _ (max'_mem s live)
  omega

private theorem grid (many : f.b*f.d ≤ q) {s : Finset ℤ}
    (all : ∀ i ∈ s, f.brackets i q) : s.card * (f.b*f.d) ≤ 2*q := by
  have bd := mul_pos f.left f.right
  rcases s.eq_empty_or_nonempty with empty | live
  · simp only [empty, card_empty, Nat.cast_zero, zero_mul]
    omega
  have low := mul_le_mul_of_nonneg_left (all _ (s.min'_mem live)).1 f.right.le
  have high := mul_le_mul_of_nonneg_left (all _ (s.max'_mem live)).2.le f.left.le
  have span := mul_le_mul_of_nonneg_right (spacing s live) bd.le
  linear_combination span + low + high + many + q * f.unit

/-- Count a cell on a grid, varying the order as well as the
sample point. The short range of orders cancels the extra weight
of an interval next to a small denominator. -/
theorem exposure {H : ℤ} {orders points : Finset ℤ} (many : f.b*f.d ≤ q)
    (size : H ≤ f.b + f.d) (cuts : ∀ i ∈ orders, f.atOrder i)
    (all : ∀ x ∈ points, f.brackets x q) :
    (orders.card : ℤ) * points.card * H ≤ 4*q := by
  have inside : orders ⊆ Ico (max f.b f.d) (f.b+f.d) := by
    intro i hi
    obtain ⟨left,right,room⟩ := cuts i hi
    exact mem_Ico.mpr ⟨max_le left right,room⟩
  have count := card_le_card inside
  rw [Int.card_Ico] at count
  have left := f.left
  have right := f.right
  have l : (orders.card : ℤ) ≤ f.b := by omega
  have r : (orders.card : ℤ) ≤ f.d := by omega
  have perOrder : (orders.card : ℤ) * H ≤ 2 * (f.b*f.d) := by
    linear_combination
      mul_le_mul_of_nonneg_left size (Int.natCast_nonneg orders.card) +
      mul_le_mul_of_nonneg_right l right.le + mul_le_mul_of_nonneg_right r left.le
  have total := mul_le_mul_of_nonneg_right perOrder (Int.natCast_nonneg points.card)
  linear_combination total + 2 * grid many all

end MatrixMortality.FareyTurn
