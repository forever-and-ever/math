import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union

/-!
# A linear bound on binary incidence witnesses

If every point has a move that takes at most D further steps to
enter a region with unique inverse readings, at most one branch
can still contribute unboundedly many words. Read lists in time order.
-/

namespace MatrixMortality.PrimeWidth

variable {α : Type*} (step : Bool → α → α)

/-- Action in time order. -/
def run (x : α) : List Bool → α
  | [] => x
  | b :: w => run (step b x) w

/-- A family of regions indexed by a remaining delay.
In the zero region the last letter and predecessor are unique. -/
structure Delay (d : ℕ) where
  /-- Points admitted with a budget of k more unrestricted steps. -/
  within : ℕ → α → Prop
  split : ∀ x, within d (step false x) ∨ within d (step true x)
  spend : ∀ {k x}, within (k+1) x → ∀ b, within k (step b x)
  closed : ∀ {x}, within 0 x → ∀ b, within 0 (step b x)
  read : ∀ {b c x z}, within 0 x → within 0 z → step b x = step c z → b = c ∧ x = z

private def head (b : Bool) : List Bool ↪ List Bool :=
  ⟨List.cons b, fun _ _ eq => (List.cons.inj eq).2⟩

private theorem head_apply (b : Bool) (w : List Bool) : head b w = b :: w := rfl

variable [DecidableEq α]

/-- All binary words of a prescribed length carrying x to y. -/
def hits (y : α) : ℕ → α → Finset (List Bool)
  | 0, x => if x = y then {[]} else ∅
  | n+1, x =>
    (hits y n (step false x)).map (head false) ∪ (hits y n (step true x)).map (head true)

variable {step} {x y z : α} {n d : ℕ}

theorem mem_hits {w : List Bool} :
    w ∈ hits step y n x ↔ w.length = n ∧ run step x w = y := by
  induction n generalizing x w with
  | zero =>
    by_cases eq : x = y
    · cases w <;> simp [hits, eq, run]
    · cases w <;> simp [hits, run, eq]
  | succ n ih =>
    cases w with
    | nil => simp [hits, Finset.mem_map, head_apply]
    | cons b w => cases b <;> simp [hits, Finset.mem_map, head_apply, ih, run]

private theorem count :
    (hits step y (n+1) x).card =
      (hits step y n (step false x)).card + (hits step y n (step true x)).card := by
  have separate : Disjoint ((hits step y n (step false x)).map (head false))
      ((hits step y n (step true x)).map (head true)) := by
    refine Finset.disjoint_left.mpr (fun _ h₀ h₁ => ?_)
    obtain ⟨u, _, hu⟩ := Finset.mem_map.mp h₀
    obtain ⟨v, _, hv⟩ := Finset.mem_map.mp h₁
    exact Bool.false_ne_true (List.cons.inj (hu.trans hv.symm)).1
  rw [hits, Finset.card_union_of_disjoint separate, Finset.card_map, Finset.card_map]

private theorem start : (hits step y 0 x).card ≤ 1 := by
  rw [hits]
  split <;> simp

namespace Delay

variable (s : Delay step d)

omit [DecidableEq α] in
private theorem tail (w : List Bool) (b : Bool) :
    run step x (w ++ [b]) = step b (run step x w) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih (x := step a x)

omit [DecidableEq α] in
private theorem stays (hx : s.within 0 x) (w : List Bool) : s.within 0 (run step x w) := by
  induction w generalizing x with
  | nil => exact hx
  | cons a w ih => exact ih (s.closed hx a)

omit [DecidableEq α] in
private theorem unique {u v : List Bool} (hx : s.within 0 x) (hz : s.within 0 z)
    (len : u.length = v.length) (endAt : run step x u = run step z v) : u = v := by
  induction u using List.reverseRecOn generalizing v with
  | nil => exact (List.length_eq_zero_iff.mp len.symm).symm
  | append_singleton u b ih =>
    cases v using List.reverseRecOn with
    | nil => simp at len
    | append_singleton v c =>
      rw [tail, tail] at endAt
      obtain ⟨letters, same⟩ := s.read (s.stays hx u) (s.stays hz v) endAt
      have initial := ih (v := v) (by simpa using len) same
      rw [initial, letters]

theorem bound {k : ℕ} (hx : s.within k x) : (hits step y n x).card ≤ 2^k := by
  induction k generalizing n x with
  | zero =>
    rw [pow_zero, Finset.card_le_one]
    intro u hu v hv
    obtain ⟨lu, eu⟩ := mem_hits.mp hu
    obtain ⟨lv, ev⟩ := mem_hits.mp hv
    exact s.unique hx hx (lu.trans lv.symm) (eu.trans ev.symm)
  | succ k ih =>
    cases n with
    | zero => exact start.trans (Nat.one_le_pow _ _ (by decide))
    | succ n =>
      rw [count, pow_succ, Nat.mul_two]
      exact Nat.add_le_add (ih (s.spend hx false)) (ih (s.spend hx true))

include s in
/-- At most one full delay budget per letter, and the empty word. -/
theorem linear : (hits step y n x).card ≤ 1+n*2^d := by
  induction n generalizing x with
  | zero => simpa using (start (step := step) (x := x) (y := y))
  | succ n ih =>
    rw [count, Nat.succ_mul, ← Nat.add_assoc]
    rcases s.split x with left | right
    · rw [Nat.add_comm (hits step y n (step false x)).card]
      exact Nat.add_le_add ih (s.bound left)
    · exact Nat.add_le_add ih (s.bound right)

end Delay
end MatrixMortality.PrimeWidth
