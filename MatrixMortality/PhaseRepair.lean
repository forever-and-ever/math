import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Repairing many translates with one list of switches

Each phase has its own injection of the switch alphabet into a group.
Choose one list of switches. After a switch the holes are those points
missing both before and after translation. Each round squares the hole
budget at the cost of discarding a small fraction of the phases.
-/

namespace MatrixMortality.PhaseRepair

open Finset

variable {G P M : Type*} [AddCommGroup G] [DecidableEq G] [Fintype P] [Fintype M]

/-- Holes remaining when the shift u may be taken or skipped. -/
def holes (s : Finset G) (u : G) := {x ∈ s | x-u ∈ s}

theorem pairs (s : Finset G) {f : M → G} (inj : Function.Injective f) :
    ∑ m, (holes s (f m)).card ≤ s.card^2 := by
  simp only [holes, card_filter]
  rw [sum_comm, sq, ← sum_const_nat (s := s) (f := fun _ => s.card) (fun _ _ => rfl)]
  refine sum_le_sum fun x _ => ?_
  rw [sum_boole, Nat.cast_id]
  exact card_le_card_of_injOn (fun m => x-f m) (fun _ h => (mem_filter.mp h).2)
    fun _ _ _ _ eq => inj (sub_right_injective eq)

private def over (s : P → Finset G) (b : ℕ) : Finset P := {p | b < (s p).card}

variable {f : P → M → G}

private theorem cost [Nonempty M] (inj : ∀ p, Function.Injective (f p)) (s : P → Finset G)
    {b c d : ℕ} (room : d*b^2 ≤ Fintype.card M * (c+1)) :
    ∃ m, d*(over (fun p => holes (s p) (f p m)) c).card ≤
      d*(over s b).card + Fintype.card P := by
  classical
  let fresh (m : M) : Finset P := {p | (s p).card ≤ b ∧ c < (holes (s p) (f p m)).card}
  have per (p : P) :
      d * (∑ m, if (s p).card ≤ b ∧ c < (holes (s p) (f p m)).card then 1 else 0) ≤
        Fintype.card M := by
    by_cases ok : (s p).card ≤ b
    · refine Nat.le_of_mul_le_mul_left (c := c+1) ?_ (Nat.succ_pos _)
      rw [mul_left_comm, mul_sum, mul_comm (c+1) (Fintype.card M)]
      refine le_trans (Nat.mul_le_mul_left d (le_trans ?_ (pairs (s p) (inj p))))
        ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ok 2)).trans room)
      refine sum_le_sum fun m _ => ?_
      split
      · next h => exact (mul_one _).le.trans h.2
      · simp
    simp [ok]
  have avg : ∑ m, d * (fresh m).card ≤ ∑ _ : M, Fintype.card P := by
    simp only [fresh, card_filter, ← mul_sum]
    rw [sum_comm, mul_sum]
    refine (sum_le_sum (fun p _ => per p)).trans (le_of_eq ?_)
    simp [sum_const, mul_comm]
  obtain ⟨m,_,good⟩ := exists_le_of_sum_le univ_nonempty avg
  have cover : over (fun p => holes (s p) (f p m)) c ⊆ over s b ∪ fresh m := by
    intro p hit
    rcases lt_or_ge b (s p).card with lost | ok
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,lost⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,ok,(mem_filter.mp hit).2⟩)
  refine ⟨m,(Nat.mul_le_mul_left _ ((card_le_card cover).trans (card_union_le _ _))).trans ?_⟩
  rw [Nat.mul_add]
  exact Nat.add_le_add_left good _

/-- A common list of k shifts suffices outside at most k/d of the phases
if the prescribed budgets reach zero in k rounds. -/
theorem repair [Nonempty M] (inj : ∀ p, Function.Injective (f p))
    (s : P → Finset G) {b : ℕ → ℕ} {d k : ℕ} (start : ∀ p, (s p).card ≤ b 0)
    (room : ∀ i < k, d*(b i)^2 ≤ Fintype.card M * (b (i+1)+1)) (finish : b k = 0) :
    ∃ l : List M, l.length = k ∧
      d * #{p | (l.foldl (fun t m => holes t (f p m)) (s p)).Nonempty} ≤
        k * Fintype.card P := by
  have rounds (i : ℕ) (hi : i ≤ k) :
      ∃ l : List M, l.length = i ∧
        d * (over (fun p => l.foldl (fun t m => holes t (f p m)) (s p)) (b i)).card ≤
          i * Fintype.card P := by
    induction i with
    | zero =>
      refine ⟨[],rfl,?_⟩
      have none (p : P) := not_lt.mpr (start p)
      simp [over, none]
    | succ i ih =>
      obtain ⟨l,size,bound⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨m,good⟩ := cost inj (fun p => l.foldl (fun t m => holes t (f p m)) (s p))
        (room i hi)
      refine ⟨l ++ [m],by simp [size],?_⟩
      rw [Nat.succ_mul]
      simpa only [List.foldl_append, List.foldl_cons, List.foldl_nil] using
        good.trans (Nat.add_le_add_right bound _)
  obtain ⟨l,size,bound⟩ := rounds k le_rfl
  refine ⟨l,size,?_⟩
  simpa only [finish, over, card_pos] using bound

end MatrixMortality.PhaseRepair
