import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cancelling two colours with two primes

Both heights increase on the recording walk. The erasing walk only has
to order each colour separately. The residues of the two valuations
force its two leading terms to be of the same colour, hence identical.
-/

namespace Planar.Cusp

/-- A site and the type of turn recorded there. -/
structure Mark where
  /-- Horizontal lattice coordinate. -/
  x : ℤ
  /-- Vertical lattice coordinate. -/
  y : ℤ
  /-- True on the vertical track, false on the horizontal track. -/
  vertical : Bool
  deriving DecidableEq

/-- A lattice displacement as a positive rational multiplier. -/
def scale (x y : ℤ) : ℚ := 36^x * 324^y

theorem scale_pos (x y : ℤ) : 0 < scale x y := mul_pos
  (zpow_pos (by norm_num) _) (zpow_pos (by norm_num) _)

theorem scale_add (x y i j : ℤ) : scale (x+i) (y+j) = scale x y * scale i j := by
  unfold scale
  rw [zpow_add₀ (by norm_num : (36 : ℚ) ≠ 0), zpow_add₀ (by norm_num : (324 : ℚ) ≠ 0)]
  ring

/-- One for horizontal marks, six for vertical marks. -/
def Mark.charge (a : Mark) : ℚ := if a.vertical then 6 else 1

/-- Contribution of one mark in coordinates based at the origin. -/
def Mark.weight (a : Mark) := a.charge / scale a.x a.y

/-- Total weight before changing back to the current coordinates. -/
def bill (S : Finset Mark) := ∑ a ∈ S, a.weight

theorem Mark.charge_pos (a : Mark) : 0 < a.charge := by
  unfold charge
  split <;> norm_num

theorem Mark.weight_pos (a : Mark) : 0 < a.weight := div_pos a.charge_pos (scale_pos ..)

variable {a b : Mark} {S E : Finset Mark}

theorem bill_pos (ne : S.Nonempty) : 0 < bill S :=
  Finset.sum_pos (fun m _ => m.weight_pos) ne

/-- The two height functionals are x+y and x+2y. -/
def Later (a b : Mark) := b.x+b.y < a.x+a.y ∧ b.x+2*b.y < a.x+2*a.y

/-- Both heights give the same strict order on the recording walk. -/
def Chain (S : Finset Mark) :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Later a b ∨ Later b a

/-- The erasing walk orders each type of mark separately. -/
def Tracks (E : Finset Mark) :=
  ∀ a ∈ E, ∀ b ∈ E, a.vertical = b.vertical → a ≠ b → Later a b ∨ Later b a

private def rank (p : ℕ) (a : Mark) := padicValRat p a.weight

private theorem ranks (a : Mark) :
    rank 2 a = (if a.vertical then 1 else 0) - 2*(a.x+a.y) ∧
    rank 3 a = (if a.vertical then 1 else 0) - 2*(a.x+2*a.y) := by
  have v : padicValRat 3 3 = 1 := by simpa using padicValRat.self (p := 3) (by decide)
  have u : padicValRat 2 2 = 1 := by simpa using padicValRat.self (p := 2) (by decide)
  have t : padicValRat 2 3 = 0 := by
    rw [show (3 : ℚ) = ↑(3 : ℕ) by norm_num, padicValRat.of_nat,
      padicValNat.eq_zero_of_not_dvd (by decide)]
    rfl
  have w : padicValRat 3 2 = 0 := by
    rw [show (2 : ℚ) = ↑(2 : ℕ) by norm_num, padicValRat.of_nat,
      padicValNat.eq_zero_of_not_dvd (by decide)]
    rfl
  have six (p : ℕ) [Fact (Nat.Prime p)] :
      padicValRat p 6 = padicValRat p 2 + padicValRat p 3 := by
    rw [show (6 : ℚ) = 2*3 by norm_num, padicValRat.mul (by norm_num) (by norm_num)]
  have form (p : ℕ) [Fact (Nat.Prime p)] :
      rank p a = padicValRat p a.charge -
        (a.x * (2*padicValRat p 6) + a.y * (2*padicValRat p 6 + 2*padicValRat p 3)) := by
    unfold rank Mark.weight
    rw [padicValRat.div a.charge_pos.ne' (scale_pos ..).ne', scale,
      padicValRat.mul (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ (by norm_num)), padicValRat.zpow, padicValRat.zpow,
      show (324 : ℚ) = 36*3^2 by norm_num, padicValRat.mul (by norm_num) (by norm_num),
      show (36 : ℚ) = 6^2 by norm_num, padicValRat.pow, padicValRat.pow]
    norm_num
  rw [form 2, form 3]
  cases h : a.vertical <;>
    simp only [Mark.charge, h, Bool.false_eq_true, ↓reduceIte, six, t, u, v, w, padicValRat.one] <;>
    constructor <;> ring

private theorem same (h : rank 2 a = rank 2 b ∨ rank 3 a = rank 3 b) :
    a.vertical = b.vertical := by
  have ra := ranks a
  have rb := ranks b
  cases ca : a.vertical <;> cases cb : b.vertical
  · rfl
  · simp only [ca, cb, Bool.false_eq_true, ↓reduceIte] at ra rb
    omega
  · simp only [ca, cb, Bool.false_eq_true, ↓reduceIte] at ra rb
    omega
  · rfl

private theorem pinpoint (p : rank 2 a = rank 2 b) (q : rank 3 a = rank 3 b) : a = b := by
  have c := same (.inl p)
  have ra := ranks a
  have rb := ranks b
  have hx : a.x = b.x := by rw [c] at ra; omega
  have hy : a.y = b.y := by rw [c] at ra; omega
  cases a
  cases b
  congr

private theorem lead (h : Later a b) : rank 2 a < rank 2 b ∧ rank 3 a < rank 3 b := by
  have ra := ranks a
  have rb := ranks b
  unfold Later at h
  split_ifs at ra rb <;> omega

private theorem lower (p : ℕ) [Fact (Nat.Prime p)] (j : ℤ) (ne : S.Nonempty)
    (lt : ∀ m ∈ S, j < rank p m) : j < padicValRat p (bill S) := by
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty ne).elim
  | @insert m T fresh ih =>
    have head := lt m (Finset.mem_insert_self ..)
    rw [bill, Finset.sum_insert fresh]
    rcases T.eq_empty_or_nonempty with rfl | tail
    · simpa [rank] using head
    · have bound := ih tail (fun b hb => lt b (Finset.mem_insert_of_mem hb))
      exact lt_of_lt_of_le (lt_min head bound)
        (padicValRat.min_le_padicValRat_add (add_pos m.weight_pos (bill_pos tail)).ne')

private theorem first (p : ℕ) [Fact (Nat.Prime p)] (ha : a ∈ S)
    (low : ∀ b ∈ S, b ≠ a → rank p a < rank p b) :
    padicValRat p (bill S) = rank p a := by
  rw [bill, ← Finset.add_sum_erase _ _ ha]
  rcases (S.erase a).eq_empty_or_nonempty with nil | ne
  · simp [nil, rank]
  · have h := lower p (rank p a) ne (fun b hb =>
      low b (Finset.mem_erase.mp hb).2 (Finset.mem_erase.mp hb).1)
    exact padicValRat.add_eq_of_lt (add_pos a.weight_pos (bill_pos ne)).ne'
      a.weight_pos.ne' (bill_pos ne).ne' h

private theorem common (hs : Chain S) (he : Tracks E) (ns : S.Nonempty)
    (ne : E.Nonempty) (eq : bill S = bill E) : ∃ m ∈ S, m ∈ E := by
  obtain ⟨s, sm, lo⟩ := S.exists_min_image (rank 2) ns
  have wins (m) (hm : m ∈ S) (diff : m ≠ s) : Later s m :=
    (hs s sm m hm diff.symm).resolve_right (fun h => (lo m hm).not_gt (lead h).1)
  have s₂ := first 2 sm (fun m hm h => (lead (wins m hm h)).1)
  have s₃ := first 3 sm (fun m hm h => (lead (wins m hm h)).2)
  obtain ⟨e, em, left⟩ := E.exists_min_image (rank 2) ne
  obtain ⟨f, fm, right⟩ := E.exists_min_image (rank 3) ne
  have e₂ := first 2 em (fun m hm h => (left m hm).lt_of_ne fun r =>
    (he e em m hm (same (.inl r)) h.symm).elim
      (fun l => (lead l).1.ne r) (fun l => (lead l).1.ne r.symm))
  have f₃ := first 3 fm (fun m hm h => (right m hm).lt_of_ne fun r =>
    (he f fm m hm (same (.inr r)) h.symm).elim
      (fun l => (lead l).2.ne r) (fun l => (lead l).2.ne r.symm))
  have p := s₂.symm.trans ((congrArg (padicValRat 2) eq).trans e₂)
  have q := s₃.symm.trans ((congrArg (padicValRat 3) eq).trans f₃)
  have color := (same (.inl p)).symm.trans (same (.inr q))
  have matchEF : e = f := by
    by_contra diff
    exact (he e em f fm color diff).elim
      (fun l => (right e em).not_gt (lead l).2) (fun l => (left f fm).not_gt (lead l).1)
  subst f
  exact ⟨s, sm, (pinpoint p q).symm ▸ em⟩

/-- An exact equality of rational sums forces cancellation site by site. -/
theorem cancel (hs : Chain S) (he : Tracks E) (eq : bill S = bill E) : S = E := by
  have left : bill (S \ E) + bill (S ∩ E) = bill S := by
    simpa [bill] using Finset.sum_sdiff (f := Mark.weight) (Finset.inter_subset_left : S ∩ E ⊆ S)
  have right : bill (E \ S) + bill (S ∩ E) = bill E := by
    simpa [bill] using Finset.sum_sdiff (f := Mark.weight) (Finset.inter_subset_right : S ∩ E ⊆ E)
  have rest := add_right_cancel (left.trans (eq.trans right.symm))
  have nil (T : Finset Mark) (h : bill T = 0) : T = ∅ :=
    T.eq_empty_or_nonempty.resolve_right (fun ne => (bill_pos ne).ne' h)
  rcases (S \ E).eq_empty_or_nonempty with h | ns
  · have z := nil _ (rest.symm.trans (by simp [h, bill]))
    exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h)
      (Finset.sdiff_eq_empty_iff_subset.mp z)
  have ne := (E \ S).eq_empty_or_nonempty.resolve_left fun h =>
    (bill_pos ns).ne' (rest.trans (by simp [h, bill]))
  have cs : Chain (S \ E) := fun a ha b hb =>
    hs a (Finset.sdiff_subset ha) b (Finset.sdiff_subset hb)
  have ce : Tracks (E \ S) := fun a ha b hb =>
    he a (Finset.sdiff_subset ha) b (Finset.sdiff_subset hb)
  obtain ⟨m, hm, other⟩ := common cs ce ns ne rest
  exact ((Finset.mem_sdiff.mp hm).2 (Finset.sdiff_subset other)).elim

end Planar.Cusp
