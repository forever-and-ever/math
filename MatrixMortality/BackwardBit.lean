import MatrixMortality.PositiveBasis
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.End
import Mathlib.Data.Rat.Defs

/-!
# Reading a bit from a later swap

Adjacent zero digits are YX YX. Interchanging the middle letters
leaves the first Y in place. This is enough to combine swaps even
when two marked zero pairs share a digit.
-/

namespace MatrixMortality.BackwardBit

open Finset PositiveBasis

local notation "Map" => Equiv.Perm ℚ

/-- Two orders giving bits, with Y of slope B. -/
structure Pair (X Y : Map) (R B : ℚ) : Prop where
  zero : ∀ z, Y (X z) = R*z
  one : ∀ z, X (Y z) = R*z+1-R
  scale : ∀ z c, Y (z+c) = Y z+B*c

variable {X Y : Map} {R B : ℚ}

private theorem Pair.swap (f : Pair X Y R B) (z : ℚ) :
    Y (Y (X z)) = R * Y z - (1-R)*B := by
  have inner : Y (X z) = X (Y z) + (R-1) := by
    rw [f.zero, f.one]
    ring
  rw [inner, f.scale, f.zero]
  ring

private theorem Pair.spell (f : Pair X Y R B) (m : ℕ) (d e : ℕ → ℚ)
    (digit : ∀ i < m, d i = 0 ∨ d i = 1)
    (mark : ∀ i < m, e i = 0 ∨ e i = 1 ∧ i+1 < m ∧ d i = 0 ∧ d (i+1) = 0) :
    ∃ W : Map, Spell X Y m m W ∧
      (∀ z, W z = R^m*z + (1-R)*∑ i ∈ range m, R^i*(d i-B*e i)) ∧
      (0 < m → d 0 = 0 → ∃ A, W = Y*A ∧ Spell X Y m (m-1) A) := by
  induction m generalizing d e with
  | zero => exact ⟨1,.empty,fun _ => by simp,fun bad => False.elim (by omega)⟩
  | succ m ih =>
    obtain ⟨W,hw,act,front⟩ := ih (fun i => d (i+1)) (fun i => e (i+1))
      (fun i hi => digit (i+1) (by omega)) fun i hi => by
        rcases mark (i+1) (by omega) with off | ⟨on,inside,u,v⟩
        · exact Or.inl off
        exact Or.inr ⟨on,by omega,u,v⟩
    have shift (z : ℚ) :
        R^(m+1)*z + (1-R)*∑ i ∈ range (m+1), R^i*(d i-B*e i) =
          R*W z + (1-R)*(d 0-B*e 0) := by
      rw [act, sum_range_succ', pow_succ' R]
      simp only [pow_succ' R, mul_assoc, ← Finset.mul_sum, pow_zero, one_mul]
      ring
    rcases mark 0 (by omega) with off | ⟨on,inside,u,v⟩
    · rcases digit 0 (by omega) with zero | one
      · refine ⟨Y*(X*W), by simpa [add_comm] using Spell.right.mul (Spell.left.mul hw),
          fun z => ?_, fun _ _ => ⟨X*W,rfl,by simpa [add_comm] using Spell.left.mul hw⟩⟩
        simp [shift, zero, off, f.zero]
      · refine ⟨X*(Y*W), by simpa [add_comm] using Spell.left.mul (Spell.right.mul hw),
          fun z => ?_, fun _ bad => False.elim (zero_ne_one (bad.symm.trans one))⟩
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, f.one, shift, one, off]
        ring
    obtain ⟨A,eq,ha⟩ := front (by omega) v
    have mid : Spell X Y (m+1) m (Y*(X*A)) := by
      have size : 1+(m-1) = m := by omega
      simpa only [zero_add, size, add_comm 1 m] using Spell.right.mul (Spell.left.mul ha)
    refine ⟨Y*(Y*(X*A)), by simpa [add_comm] using Spell.right.mul mid,
      fun z => ?_, fun _ _ => ⟨_,rfl,by simpa using mid⟩⟩
    rw [shift, eq, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, f.swap, u, on]
    ring

/-- All indicated interchanges fit a single word with m copies
of each letter. The swap after h+i pairs contributes at index i. -/
theorem read (f : Pair X Y R B) (m h : ℕ) (d e : ℕ → ℚ)
    (digit : ∀ i < m, d i = 0 ∨ d i = 1)
    (mark : ∀ i, e i = 0 ∨ e i = 1 ∧ i+h+1 < m ∧ d (i+h) = 0 ∧ d (i+h+1) = 0) :
    ∃ W : Map, Spell X Y m m W ∧
      ∀ z, W z = R^m*z + (1-R)*∑ i ∈ range m, R^i*(d i-R^h*B*e i) := by
  let u (i : ℕ) := if i < h then 0 else e (i-h)
  have back (i : ℕ) : u (h+i) = e i := by simp [u]
  have legal (j : ℕ) (_ : j < m) :
      u j = 0 ∨ u j = 1 ∧ j+1 < m ∧ d j = 0 ∧ d (j+1) = 0 := by
    by_cases early : j < h
    · exact Or.inl (if_pos early)
    have eq : j-h+h = j := Nat.sub_add_cancel (by omega)
    simpa only [u, if_neg early, eq] using mark (j-h)
  obtain ⟨W,hw,act,_⟩ := f.spell m d u digit legal
  have late (j : ℕ) (hj : m ≤ j) : u j = 0 := by
    by_cases early : j < h
    · exact if_pos early
    have off := (mark (j-h)).resolve_right (fun x => by have := x.2.1; omega)
    exact (if_neg early).trans off
  have shift : ∑ i ∈ range m, R^i*(B*u i) = ∑ i ∈ range m, R^i*(R^h*B*e i) := by
    let g (i : ℕ) := R^i*(B*u i)
    have pre : ∑ i ∈ range h, g i = 0 := sum_eq_zero fun i hi => by
      simp [g, u, mem_range.mp hi]
    have post : ∑ i ∈ range h, g (m+i) = 0 := sum_eq_zero fun i _ => by
      simp [g, late (m+i) (by omega)]
    have whole := sum_range_add g m h
    rw [post, add_zero, add_comm m h, sum_range_add, pre, zero_add] at whole
    refine whole.symm.trans (sum_congr rfl fun i _ => ?_)
    dsimp only [g]
    rw [back, pow_add]
    ring
  refine ⟨W,hw,fun z => ?_⟩
  rw [act]
  simp only [mul_sub, sum_sub_distrib, shift]

end MatrixMortality.BackwardBit
