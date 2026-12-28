import Mathlib.Data.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Doubling and an eighth of a turn

Words act on the left on integral columns. Every nonzero column can
be sent to the horizontal axis. Every word fixing that axis fixes
the vertical axis too. The latter fact uses the parity of a reduced
first column, without dividing the actual word matrix by its content.
-/

namespace MatrixMortality.HalfTurn

/-- The four entries of a product of the two actual letters, in row order. -/
inductive Spells : ℤ → ℤ → ℤ → ℤ → Prop
  | start : Spells 1 0 0 1
  | double {a b c d} : Spells a b c d → Spells (2*a) (2*b) c d
  | turn {a b c d} : Spells a b c d → Spells (a-c) (b-d) (a+c) (b+d)

variable {a b c d : ℤ}

/-- In particular the zero column cannot occur in an axis calculation. -/
theorem Spells.determinant (w : Spells a b c d) : 0 < a*d-b*c := by
  induction w with
  | start => decide
  | double _ ih => linear_combination 2 * ih
  | turn _ ih => linear_combination 2 * ih

private theorem Spells.preDouble (w : Spells a b c d) : Spells (2*a) b (2*c) d := by
  induction w with
  | start => exact Spells.start.double
  | double _ ih => exact ih.double
  | turn _ ih => simpa only [mul_sub, mul_add] using ih.turn

private theorem Spells.preTurn (w : Spells a b c d) : Spells (a+b) (b-a) (c+d) (d-c) := by
  induction w with
  | start => exact Spells.start.turn
  | double _ ih => simpa only [mul_add, mul_sub] using ih.double
  | turn _ ih =>
    convert ih.turn using 1 <;> ring

private theorem Spells.swap (w : Spells a b c d) : Spells (2*b) (-2*a) (2*d) (-2*c) := by
  convert w.preTurn.preTurn using 1 <;> ring

/-- A word sending the input to infinity, detected by its bottom row. -/
def Lands (u v : ℤ) := ∃ a b c d, Spells a b c d ∧ c*u + d*v = 0

private theorem shrink {u v x y : ℤ} (hu : 2*x = u-v) (hv : 2*y = u+v)
    (a : u ≠ 0) (b : v ≠ 0) : x.natAbs + y.natAbs < u.natAbs + v.natAbs := by
  omega

/-- Descent by halving an even entry or taking two half-sums. -/
theorem lands (u v : ℤ) : Lands u v := by
  by_cases a : u = 0
  · exact ⟨_, _, _, _, Spells.start.swap, by simp [a]⟩
  by_cases b : v = 0
  · exact ⟨_, _, _, _, Spells.start, by simp [b]⟩
  by_cases top : 2 ∣ u
  · obtain ⟨x, hx⟩ := top
    have dec : x.natAbs + v.natAbs < u.natAbs + v.natAbs := by omega
    obtain ⟨_, _, r, s, w, eq⟩ := lands x v
    refine ⟨_, _, _, _, w.swap.preDouble.swap, ?_⟩
    rw [hx]
    linear_combination -8 * eq
  by_cases bot : 2 ∣ v
  · obtain ⟨y, hy⟩ := bot
    have dec : u.natAbs + y.natAbs < u.natAbs + v.natAbs := by omega
    obtain ⟨_, _, r, s, w, eq⟩ := lands u y
    refine ⟨_, _, _, _, w.preDouble, ?_⟩
    rw [hy]
    linear_combination 2 * eq
  obtain ⟨x, hx⟩ : ∃ x, 2*x = u-v := ⟨(u-v)/2, by omega⟩
  obtain ⟨y, hy⟩ : ∃ y, 2*y = u+v := ⟨(u+v)/2, by omega⟩
  have dec := shrink hx hy a b
  obtain ⟨_, _, r, s, w, eq⟩ := lands x y
  exact ⟨_, _, _, _, w.preTurn, by linear_combination 2 * eq - r * hx - s * hy⟩
termination_by u.natAbs + v.natAbs
decreasing_by all_goals assumption

private inductive Tip
  | axes | top | bottom | odd

/-- After deleting an initial run on the axes, the remaining moves
double one row or turn. Opposite doublings and consecutive turns cancel. -/
private inductive Form : Tip → ℤ → ℤ → ℤ → ℤ → Prop
  | straight {a d : ℤ} : a ≠ 0 → Form .axes a 0 0 d
  | crossed {b c : ℤ} : c ≠ 0 → Form .axes 0 b c 0
  | top {i : Tip} {a b c d : ℤ} : i ≠ .axes → i ≠ .bottom → Form i a b c d →
      Form .top (2*a) (2*b) c d
  | bottom {i : Tip} {a b c d : ℤ} : i ≠ .axes → i ≠ .top → Form i a b c d →
      Form .bottom a b (2*c) (2*d)
  | odd {i : Tip} {a b c d : ℤ} : i ≠ .odd → Form i a b c d → Form .odd (a-c) (b-d) (a+c) (b+d)

private def Tip.flip : Tip → Tip
  | .top => .bottom
  | .bottom => .top
  | i => i

private theorem Tip.excludes {i j : Tip} (h : i ≠ j) : i.flip ≠ j.flip := by
  intro e
  have twice (t : Tip) : t.flip.flip = t := by cases t <;> rfl
  exact h ((twice i).symm.trans ((congrArg Tip.flip e).trans (twice j)))

private theorem Form.scale {i} (h : Form i a b c d) : Form i (2*a) (2*b) (2*c) (2*d) := by
  induction h with
  | @straight a d ne => simp only [mul_zero]; exact Form.straight (mul_ne_zero (by decide) ne)
  | @crossed b c ne => simp only [mul_zero]; exact Form.crossed (mul_ne_zero (by decide) ne)
  | top na nb _ ih => exact Form.top na nb ih
  | bottom na nt _ ih => exact Form.bottom na nt ih
  | odd no _ ih => simpa only [mul_sub, mul_add] using Form.odd no ih

private theorem Form.rotate {i} (h : Form i a b c d) : Form i.flip (-c) (-d) a b := by
  induction h with
  | @straight a d ne => simp only [neg_zero]; exact Form.crossed ne
  | @crossed b c ne => simp only [neg_zero]; exact Form.straight (neg_ne_zero.mpr ne)
  | @top i _ _ _ _ na nb _ ih =>
    exact Form.bottom (Tip.excludes na) (Tip.excludes nb) ih
  | @bottom i _ _ _ _ na nt _ ih =>
    rw [← mul_neg, ← mul_neg]
    exact Form.top (Tip.excludes na) (Tip.excludes nt) ih
  | @odd i _ _ _ _ no _ ih =>
    change Form .odd _ _ _ _
    convert Form.odd (Tip.excludes no) ih using 1 <;> ring

private theorem normal (w : Spells a b c d) : ∃ i, Form i a b c d := by
  induction w with
  | start => exact ⟨_, Form.straight (by decide)⟩
  | double _ ih =>
    obtain ⟨i, h⟩ := ih
    cases i with
    | axes =>
      cases h with
      | straight ne => exact ⟨_, Form.straight (mul_ne_zero (by decide) ne)⟩
      | crossed ne => exact ⟨_, Form.crossed ne⟩
    | top => exact ⟨_, Form.top (by nofun) (by nofun) h⟩
    | odd => exact ⟨_, Form.top (by nofun) (by nofun) h⟩
    | bottom =>
      cases h with
      | bottom _ _ prev => exact ⟨_, prev.scale⟩
  | turn _ ih =>
    obtain ⟨i, h⟩ := ih
    cases i with
    | axes => exact ⟨_, Form.odd (by nofun) h⟩
    | top => exact ⟨_, Form.odd (by nofun) h⟩
    | bottom => exact ⟨_, Form.odd (by nofun) h⟩
    | odd =>
      cases h with
      | @odd j _ _ _ _ _ prev =>
        refine ⟨j.flip, ?_⟩
        convert prev.rotate.scale using 1 <;> ring

private def Fits : Tip → ℤ → ℤ → Prop
  | .axes, x, y => (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1)
  | .top, x, y => x ≠ 0 ∧ x % 2 = 0 ∧ y % 2 = 1
  | .bottom, x, y => y ≠ 0 ∧ x % 2 = 1 ∧ y % 2 = 0
  | .odd, x, y => x % 2 = 1 ∧ y % 2 = 1

private theorem Form.parity {i} (h : Form i a b c d) :
    ∃ k x y : ℤ, k ≠ 0 ∧ a = k*x ∧ c = k*y ∧ Fits i x y := by
  induction h with
  | straight ne => exact ⟨_, 1, 0, ne, (mul_one _).symm, (mul_zero _).symm, Or.inl ⟨rfl, rfl⟩⟩
  | crossed ne => exact ⟨_, 0, 1, ne, (mul_zero _).symm, (mul_one _).symm, Or.inr ⟨rfl, rfl⟩⟩
  | @top i _ _ _ _ na nb _ ih =>
    obtain ⟨k, x, y, nk, rfl, rfl, fit⟩ := ih
    refine ⟨k, 2*x, y, nk, by ring, rfl, ?_⟩
    cases i <;> simp only [Fits] at fit ⊢ <;> first | contradiction | omega
  | @bottom i _ _ _ _ na nt _ ih =>
    obtain ⟨k, x, y, nk, rfl, rfl, fit⟩ := ih
    refine ⟨k, x, 2*y, nk, rfl, by ring, ?_⟩
    cases i <;> simp only [Fits] at fit ⊢ <;> first | contradiction | omega
  | @odd i _ _ _ _ no _ ih =>
    obtain ⟨k, x, y, nk, rfl, rfl, fit⟩ := ih
    refine ⟨k, x-y, x+y, nk, (mul_sub k x y).symm, (mul_add k x y).symm, ?_⟩
    cases i <;> simp only [Fits] at fit ⊢ <;> first | contradiction | omega

/-- At infinity the stabilizer also fixes zero. -/
theorem stabilizer (w : Spells a b 0 d) : b = 0 := by
  obtain ⟨i, h⟩ := normal w
  obtain ⟨k, x, y, nk, _, row, fit⟩ := h.parity
  have zero : y = 0 := (mul_eq_zero.mp row.symm).resolve_left nk
  have axes : i = .axes := by
    cases i <;> simp only [Fits] at fit <;> first | rfl | omega
  subst i
  cases h with
  | straight => rfl
  | crossed bad => exact (bad rfl).elim

end MatrixMortality.HalfTurn
