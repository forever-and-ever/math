import MatrixMortality.ReturnCone
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Field.Basic

/-!
# A finite entrance test for the real cone

The test uses rational inequalities only. It applies to every x with
|x| ≤ 2, including inputs w of arbitrarily large negative magnitude.
-/

namespace MatrixMortality.ReturnHinge

/-- A closed symmetric interval, with bounds propagated by interval arithmetic. -/
def Cap (x b : ℚ) := |x| ≤ b

namespace Cap

variable {x y a b : ℚ}

theorem relax (h : Cap x a) (le : a ≤ b) : Cap x b :=
  le_trans h le

theorem add (h : Cap x a) (k : Cap y b) : Cap (x+y) (a+b) :=
  (abs_add_le x y).trans (add_le_add h k)

theorem sub (h : Cap x a) (k : Cap y b) : Cap (x-y) (a+b) :=
  (abs_sub x y).trans (add_le_add h k)

theorem mul (h : Cap x a) (k : Cap y b) : Cap (x*y) (a*b) := by
  unfold Cap
  rw [abs_mul]
  exact mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)

theorem pow (h : Cap x a) (n : ℕ) : Cap (x^n) (a^n) := by
  unfold Cap
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) h _

theorem neg (h : Cap x a) : Cap (-x) a := by
  simpa [Cap] using h

theorem div (h : Cap x a) (k : Cap y⁻¹ b) : Cap (x/y) (a*b) := by
  rw [div_eq_mul_inv]
  exact h.mul k

theorem one : Cap 1 1 := by simp [Cap]

end Cap

namespace Hinge

/-- Magnitude tests on the parameters, independent of the input to the clock. -/
structure Narrow (p : Hinge) : Prop where
  /-- The pole parameter is near minus one. -/
  edge : |p.a+1| ≤ 1/1000
  /-- Small diagonal eigenvalue. -/
  slope : |p.h| ≤ 1
  /-- Large trace. -/
  scale : |p.theta⁻¹| ≤ 1/1000

variable {p : Hinge} {x t d : ℚ}

namespace Narrow

theorem left (h : p.Narrow) : Cap p.a 2 := by
  have edge := abs_le.mp h.edge
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem right (h : p.Narrow) : Cap p.a⁻¹ 2 := by
  have lower : 1/2 ≤ |p.a| := by linarith [(abs_le.mp h.edge).2,neg_le_abs p.a]
  unfold Cap
  rw [abs_inv,inv_le_comm₀ (by linarith) (by norm_num)]
  exact (by norm_num : (2:ℚ)⁻¹ ≤ 1/2).trans lower

theorem offset (h : p.Narrow) : Cap p.delta (1/100) := by
  have a : p.a ≠ 0 := by linarith [(abs_le.mp h.edge).2]
  have edge : Cap (p.a+1) (1/1000) := h.edge
  have eq : p.delta = (p.a+1)*(p.a-1)/p.a := by
    unfold delta
    field_simp
    ring
  rw [eq]
  exact ((edge.mul (h.left.sub Cap.one)).div h.right).relax (by norm_num)

private theorem square (p : Hinge) : Cap (1+p.a^2)⁻¹ 1 := by
  have ge : 1 ≤ 1+p.a^2 := le_add_of_nonneg_right (sq_nonneg _)
  unfold Cap
  rw [abs_inv,abs_of_pos (zero_lt_one.trans_le ge)]
  exact inv_le_one_of_one_le₀ ge

theorem debts (h : p.Narrow) :
    Cap p.loss (1/100) ∧ Cap p.gain (1/1000) := by
  have slope : Cap p.h 1 := h.slope
  have scale : Cap p.theta⁻¹ (1/1000) := h.scale
  have low := (h.left.pow 2).mul (Cap.one.add slope)
  have high := slope.mul (h.left.pow 2)
  unfold loss gain
  have lo : Cap ((1+p.a^2)*p.theta)⁻¹ (1/1000*1) := by
    rw [mul_inv_rev]
    exact scale.mul (square p)
  have hi : Cap ((1+p.a^2)*p.theta^2)⁻¹ ((1/1000)^2*1) := by
    rw [mul_inv_rev,← inv_pow]
    exact (scale.pow 2).mul (square p)
  exact ⟨(low.div lo).relax (by norm_num),
    (high.div hi).relax (by norm_num)⟩

theorem stable (h : p.Narrow) : Stable p.loss p.gain := by
  obtain ⟨l,g⟩ := h.debts
  have le := (abs_le.mp l).2
  exact ⟨by linarith,by linarith [(abs_le.mp g).1]⟩

private theorem fourth (h : p.Narrow) (f : p.Focus t d) (u : Cap x 2) :
    Cap (p.lower x 3-1) (1/16) ∧ Cap (p.upper x 3) (1/16) := by
  have slope : Cap p.h 1 := h.slope
  have scale : Cap p.theta⁻¹ (1/1000) := h.scale
  have denom : Cap ((1+p.a^2)*p.theta)⁻¹ (1/1000*1) := by
    rw [mul_inv_rev]
    exact scale.mul (square p)
  have lower := (((h.left.pow 3).mul u).add
    ((h.left.pow 2).mul (Cap.one.add slope))).sub ((h.left.mul slope).mul u)
  have upper := ((((h.left.pow 4).mul u).add (h.left.pow 3)).sub
    (h.left.mul slope)).add (slope.mul u)
  rw [(f.fourth x).1,(f.fourth x).2,sub_right_comm,sub_self,zero_sub]
  exact ⟨(lower.div denom).neg.relax (by norm_num),(h.offset.sub (upper.div denom)).relax
    (by norm_num)⟩

theorem aperture (h : p.Narrow) (f : p.Focus t d) (u : |x| ≤ 2) :
    Aperture (p.lower x) (p.upper x) := by
  obtain ⟨l,g⟩ := h.debts
  obtain ⟨den,num⟩ := h.fourth f u
  have small : Cap (p.lower x 1) 5 :=
    (Cap.one.add (h.left.mul u)).relax (by norm_num)
  have far : Cap (p.upper x 1) 10 :=
    ((Cap.one.add (h.left.mul u)).neg.div h.right).relax (by norm_num)
  have pole : Cap (p.upper x 2) 4 := (h.offset.sub u).relax (by norm_num)
  refine ⟨rfl,pole,?_,?_⟩
  · intro n lo hi
    rcases (show n = 3 ∨ n = 4 by omega) with rfl|rfl
    · exact den.relax (by norm_num)
    · rw [p.lower_follows x 1,add_sub_right_comm,sub_right_comm]
      exact ((den.sub (l.mul Cap.one)).add (g.mul small)).relax (by norm_num)
  · intro n lo hi
    rcases (show n = 3 ∨ n = 4 by omega) with rfl|rfl
    · exact num.relax (by norm_num)
    · rw [p.upper_follows x 1]
      exact ((num.sub (l.mul pole)).add (g.mul far)).relax (by norm_num)

end Narrow
end Hinge
end MatrixMortality.ReturnHinge
