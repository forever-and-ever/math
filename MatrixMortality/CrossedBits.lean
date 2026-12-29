import Mathlib.Tactic.LinearCombination
import MatrixMortality.BackwardBit
import Mathlib.Algebra.Ring.GeomSum

/-!
# Swaps that pay for one another

Interchanging the middle two letters in adjacent one digits changes
a later bit. The same operation on zeros changes an earlier one.
Use a block of the first kind of swaps followed by a block of the
second. Either block may also contain unchanged digits of both kinds.
-/

namespace MatrixMortality.CrossedBits

open Finset PositiveBasis

local notation "Map" => Equiv.Perm ℚ

private def mirror : Map where
  toFun z := 1-z
  invFun z := 1-z
  left_inv z := sub_sub_cancel _ z
  right_inv z := sub_sub_cancel _ z

private def flip (f : Map) : Map := mirror * f * mirror

private theorem flip_apply (f : Map) (z : ℚ) : flip f z = 1-f (1-z) := rfl

private theorem twice (f : Map) : flip (flip f) = f := by
  ext z
  simp only [flip_apply, sub_sub_cancel]

private theorem transport {X Y W : Map} {m n : ℕ} (w : Spell Y X m n W) :
    Spell (flip X) (flip Y) n m (flip W) := by
  induction w with
  | empty =>
    have eq : flip 1 = 1 := by
      ext z
      exact sub_sub_cancel (1 : ℚ) z
    rw [eq]
    exact .empty
  | left => exact .right
  | right => exact .left
  | @mul i k j l a b _ _ lft rgt =>
    have eq : flip (a*b) = flip a * flip b := by
      ext z
      simp only [flip_apply, Equiv.Perm.mul_apply, sub_sub_cancel]
    rw [eq]
    exact lft.mul rgt

variable {X Y : Map} {R U B : ℚ}

/-- A switch at i on the ones adds U times the i-th weight.
Consecutive switches can share a digit. -/
theorem forward (pair : BackwardBit.Pair X Y R B) (scale : ∀ z c, X (z+c) = X z+U*c)
    (m : ℕ) (d f : ℕ → ℚ) (bits : ∀ i < m, d i = 0 ∨ d i = 1)
    (marks : ∀ i, f i = 0 ∨ f i = 1 ∧ i+1 < m ∧ d i = 1 ∧ d (i+1) = 1) :
    ∃ W : Map, Spell X Y m m W ∧
      ∀ z, W z = R^m*z + (1-R)*∑ i ∈ range m, R^i*(d i+U*f i) := by
  have dual : BackwardBit.Pair (flip Y) (flip X) R U := {
    zero z := by rw [flip_apply, flip_apply, sub_sub_cancel, pair.one]; ring
    one z := by rw [flip_apply, flip_apply, sub_sub_cancel, pair.zero]; ring
    scale z c := by
      rw [flip_apply, flip_apply, show 1-(z+c) = (1-z)+(-c) by ring, scale]
      ring }
  have off (i : ℕ) : f i = 0 ∨
      f i = 1 ∧ i+0+1 < m ∧ 1-d (i+0) = 0 ∧ 1-d (i+0+1) = 0 := by
    rcases marks i with zero | ⟨one,inside,l,r⟩
    · exact Or.inl zero
    exact Or.inr ⟨one,inside,sub_eq_zero.mpr l.symm,sub_eq_zero.mpr r.symm⟩
  obtain ⟨W,hw,act⟩ := BackwardBit.read dual m 0 (fun i => 1-d i) f
    (fun i hi => by rcases bits i hi with h | h <;> simp [h]) off
  refine ⟨flip W, by simpa only [twice] using transport hw, fun z => ?_⟩
  have total := geom_sum_mul R m
  rw [flip_apply, act]
  simp only [pow_zero, one_mul, mul_sub, mul_one, sum_sub_distrib, mul_add, sum_add_distrib]
  linear_combination total

/-- Read m+n bits with both kinds of switches. Backward switch i
is numbered locally within the second block, before subtracting
the delay by the slope B of Y. -/
theorem read (pair : BackwardBit.Pair X Y R B) (scale : ∀ z c, X (z+c) = X z+U*c)
    (m n : ℕ) (d f b e : ℕ → ℚ) (first : ∀ i < m, d i = 0 ∨ d i = 1)
    (second : ∀ i < n, b i = 0 ∨ b i = 1)
    (ones : ∀ i, f i = 0 ∨ f i = 1 ∧ i+1 < m ∧ d i = 1 ∧ d (i+1) = 1)
    (zeros : ∀ i, e i = 0 ∨ e i = 1 ∧ i+1 < n ∧ b i = 0 ∧ b (i+1) = 0) :
    ∃ W : Map, Spell X Y (m+n) (m+n) W ∧ ∀ z,
      W z = R^(m+n)*z + (1-R)*((∑ i ∈ range m, R^i*(d i+U*f i)) +
        R^m*∑ i ∈ range n, R^i*(b i-B*e i)) := by
  obtain ⟨L,hl,left⟩ := forward pair scale m d f first ones
  obtain ⟨H,hh,right⟩ := BackwardBit.read pair n 0 b e second zeros
  refine ⟨L*H,hl.mul hh,fun z => ?_⟩
  rw [Equiv.Perm.mul_apply, left, right, pow_zero, one_mul, pow_add]
  ring

end MatrixMortality.CrossedBits
