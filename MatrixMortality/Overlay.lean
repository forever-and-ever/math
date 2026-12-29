import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Missing values from collisions

In a finite family of projections, split the comparisons with one
fixed input into ordinary pairs and the expensive pairs with a long
common prefix. Only the latter need an extra budget.
-/

namespace MatrixMortality.Overlay

open Finset

variable {X Y M : Type*} [Fintype X] [Fintype M] [DecidableEq Y]

private def load (p : X → Y) (y : Y) : ℕ := #{x | p x = y}

private def energy (p : X → Y) : ℕ := ∑ x, load p (p x)

private theorem support (p : X → Y) :
    Fintype.card X ^ 2 ≤ (univ.image p).card * energy p := by
  let s := univ.image p
  have maps (x : X) (_ : x ∈ univ) : p x ∈ s := mem_image_of_mem _ (mem_univ _)
  have mass : ∑ y ∈ s, load p y = Fintype.card X := by
    rw [show (∑ y ∈ s, load p y) = _ from sum_card_fiberwise_eq_card_filter univ s p]
    exact congrArg card (filter_true_of_mem maps) |>.trans card_univ
  have squares : ∑ y ∈ s, load p y ^ 2 = energy p := by
    rw [energy, ← sum_fiberwise_of_maps_to maps]
    refine sum_congr rfl fun y _ => ?_
    rw [sq]
    exact (sum_const_nat (m := load p y) fun x h =>
      congrArg (load p) (mem_filter.mp h).2).symm
  have cs : (∑ y ∈ s, load p y)^2 ≤ (∑ _ ∈ s, 1) * ∑ y ∈ s, load p y^2 :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun _ _ => Nat.zero_le _)
      (fun _ _ => Nat.zero_le _) (fun _ _ => by rw [one_mul])
  simpa only [mass, squares, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] using cs

/-- How many projections fail to separate a pair. -/
def ties (p : M → X → Y) (x y : X) := #{m | p m y = p m x}

variable [Fintype Y] [DecidableEq X] [Nonempty X] [Nonempty M]

/-- A charge of w means that the pair collides at most w times as
often as uniform. A bound on the total charge buys one dense image. -/
theorem dense (p : M → X → Y) (early : X → Finset X) (w : X → X → ℕ) {d : ℕ}
    (fair : ∀ x, Fintype.card Y * ∑ y ∈ early x, ties p x y ≤
      Fintype.card M * Fintype.card X)
    (rate : ∀ x y, y ∉ early x → Fintype.card Y * ties p x y ≤ Fintype.card M * w x y)
    (budget : ∀ x, d * ∑ y ∈ (early x)ᶜ, w x y ≤ Fintype.card X) :
    ∃ m, d * (univ.image (p m))ᶜ.card ≤ (univ.image (p m)).card := by
  have row (x : X) : d * (Fintype.card Y * ∑ y, ties p x y) ≤
      Fintype.card M * ((d+1) * Fintype.card X) := by
    have late := sum_le_sum (s := (early x)ᶜ) fun y h => rate x y (mem_compl.mp h)
    rw [← mul_sum, ← mul_sum] at late
    rw [← sum_add_sum_compl (early x), mul_add, mul_add]
    refine (Nat.add_le_add (Nat.mul_le_mul_left d (fair x))
      (Nat.mul_le_mul_left d late)).trans ?_
    rw [mul_left_comm d (Fintype.card M), mul_left_comm d (Fintype.card M),
      Nat.succ_mul, mul_add]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (budget x)) _
  have avg : ∑ m, d * (Fintype.card Y * energy (p m)) ≤
      ∑ _ : M, (d+1) * Fintype.card X^2 := by
    have count (x : X) : ∑ m, load (p m) (p m x) = ∑ y, ties p x y := by
      simp only [load, ties, card_filter]
      exact sum_comm
    simp only [energy, ← mul_sum]
    rw [sum_comm]
    simp_rw [count]
    rw [Finset.mul_sum univ _ (Fintype.card Y), mul_sum]
    refine (sum_le_sum fun x _ => row x).trans (le_of_eq ?_)
    simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]
    ring
  obtain ⟨m,_,low⟩ := exists_le_of_sum_le univ_nonempty avg
  let s := univ.image (p m)
  have room : d * Fintype.card Y ≤ s.card * (d+1) := by
    refine Nat.le_of_mul_le_mul_right (c := Fintype.card X^2) ?_ (Nat.pow_pos Fintype.card_pos)
    refine (Nat.mul_le_mul_left _ (support (p m))).trans ?_
    rw [mul_left_comm (d * _), mul_assoc d, mul_assoc s.card (d+1)]
    exact Nat.mul_le_mul_left _ low
  refine ⟨m,?_⟩
  rw [← card_add_card_compl s, mul_add, Nat.mul_succ, mul_comm d s.card] at room
  exact Nat.le_of_add_le_add_left room

end MatrixMortality.Overlay
