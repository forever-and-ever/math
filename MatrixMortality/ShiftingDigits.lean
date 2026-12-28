import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Expansion with changing digit sets

If every shift is a sum of L digits, each escape from a set S
has a first step in the outer boundary of S. Count first steps
before choosing the next digit set.
-/

namespace MatrixMortality.ShiftingDigits

open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private def escape (s : Finset G) (a : G) := {x ∈ s | x+a ∉ s}

private theorem route (s d : Finset G) {L : ℕ} (f : ℕ → G) (uses : ∀ i < L, f i ∈ d) :
    (escape s (∑ i ∈ range L, f i)).card ≤ L * ((s+d) \ s).card := by
  induction L with
  | zero => simp [escape]
  | succ l ih =>
    let a := ∑ i ∈ range l, f i
    let edge := {x ∈ s | x+a ∈ s ∧ x+a+f l ∉ s}
    have pay : edge.card ≤ ((s+d) \ s).card := by
      refine card_le_card_of_injOn (fun x => x+a+f l) ?_
        (fun x _ y _ eq => add_right_cancel (add_right_cancel eq))
      intro x hx
      obtain ⟨inside,outside⟩ := (mem_filter.mp hx).2
      exact mem_sdiff.mpr ⟨mem_add.mpr ⟨_,inside,_,uses l (by omega),rfl⟩,outside⟩
    have trapped : escape s (a+f l) ⊆ escape s a ∪ edge := by
      intro x hx
      obtain ⟨start,last⟩ := mem_filter.mp hx
      by_cases keep : x+a ∈ s
      · exact mem_union_right _ (mem_filter.mpr ⟨start,keep,add_assoc x a (f l) ▸ last⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨start,keep⟩)
    rw [sum_range_succ, Nat.succ_mul]
    exact (card_le_card trapped).trans ((card_union_le _ _).trans
      (Nat.add_le_add (ih (fun i hi => uses i (by omega))) pay))

variable [Fintype G]

private theorem mass (s : Finset G) :
    ∑ a, (escape s a).card = s.card * (Fintype.card G - s.card) := by
  have each (x : G) : ∑ a, (if x+a ∉ s then 1 else 0 : ℕ) = Fintype.card G - s.card := by
    have translate : ∑ a, (if x+a ∉ s then 1 else 0 : ℕ) =
        ∑ a, (if a ∉ s then 1 else 0 : ℕ) :=
      Equiv.sum_comp (Equiv.addLeft x) (fun a => if a ∉ s then (1 : ℕ) else 0)
    rw [translate, sum_boole, Nat.cast_id, ← sdiff_eq_filter, card_sdiff_of_subset
      (subset_univ _), card_univ]
  simp only [escape, card_filter]
  rw [sum_comm]
  exact sum_const_nat (fun x _ => each x)

/-- Below half the group, a digit set of order L adds at least
one part in 2L to the number of possible sums. -/
theorem expand {s d : Finset G} (small : 2*s.card ≤ Fintype.card G) {L : ℕ}
    (basis : ∀ a : G, ∃ f : ℕ → G, (∀ i < L, f i ∈ d) ∧ ∑ i ∈ range L, f i = a) :
    s.card ≤ 2*L*((s+d) \ s).card := by
  have exits (a : G) : (escape s a).card ≤ L * ((s+d) \ s).card := by
    obtain ⟨f,uses,rfl⟩ := basis a
    exact route s d f uses
  have total := sum_le_sum (s := univ) (fun a _ => exits a)
  rw [mass, sum_const_nat (m := L * ((s+d) \ s).card) (fun _ _ => rfl), card_univ] at total
  have room : Fintype.card G ≤ 2*(Fintype.card G - s.card) := by omega
  refine Nat.le_of_mul_le_mul_right (b := 2*L*((s+d) \ s).card)
    (c := Fintype.card G) ?_ Fintype.card_pos
  refine (Nat.mul_le_mul_left _ room).trans ?_
  rw [mul_left_comm, mul_comm _ (Fintype.card G), mul_assoc 2, mul_left_comm (Fintype.card G)]
  exact Nat.mul_le_mul_left 2 total

end MatrixMortality.ShiftingDigits
