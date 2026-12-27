import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reading a marked path backwards

If the next inverse move at each mark is forced, its log derivative
is an additive weight. A path from one cycle to another then preserves
the mean weight. At a parabolic mark the inverse loop can move a pair
straddling infinity to a definite separation.
-/

namespace MatrixMortality.TurnGap

variable {X : Type*} (f : X → X) (w : X → ℝ)

/-- Add the weights of n moves from x. -/
def charge (x : X) : ℕ → ℝ
  | 0 => 0
  | n+1 => w x + charge (f x) n

variable {f} {n m : ℕ} {x : X}

private theorem append (x : X) (i j : ℕ) :
    charge f w x (i+j) = charge f w x i + charge f w (f^[i] x) j := by
  induction i generalizing x with
  | zero => simp [charge]
  | succ i ih => rw [Nat.succ_add, charge, ih, charge, Function.iterate_succ_apply,add_assoc]

private theorem repeat_cycle (h : f^[n] x = x) (m : ℕ) :
    charge f w x (n*m) = m*charge f w x n := by
  induction m with
  | zero => simp [charge]
  | succ m ih =>
    rw [Nat.mul_succ, Nat.add_comm, append, h, ih]
    push_cast
    ring

/-- Even if the two circuits have different lengths, their means agree. -/
theorem one_exit (h : f^[n] x = x) (k : ℕ) (j : f^[m] (f^[k] x) = f^[k] x) :
    (m : ℝ)*charge f w x n = n*charge f w (f^[k] x) m := by
  have shift : charge f w (f^[k] x) n = charge f w x n := by
    have a := append (f := f) w x k n
    rw [Nat.add_comm,append,h] at a
    exact add_left_cancel (a.symm.trans (add_comm _ _))
  have loop : f^[n] (f^[k] x) = f^[k] x := by
    rw [← Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply,h]
  rw [← shift,← repeat_cycle w loop,← repeat_cycle w j,Nat.mul_comm]

/-- In the chart at infinity the loop is t ↦ t+1. The left point
lands in a fixed compact window while the right point stays far out. -/
theorem parabolic {t a b : ℝ} (left : a < -t-1) (right : t < b) :
    ∃ n : ℕ, 0 < n ∧ -t-1 < a+n ∧ a+n ≤ -t ∧ t < b+n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (-t-a)
  have ex : ∃ k : ℕ, -t-a < k := ⟨n,hn⟩
  let k := Nat.find ex
  have upper : -t-a < k := Nat.find_spec ex
  have step : 0 < k := by
    by_contra! zero
    have eq := Nat.eq_zero_of_le_zero zero
    rw [eq,Nat.cast_zero] at upper
    linarith
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero step.ne'
  have lower : (d : ℝ) ≤ -t-a :=
    le_of_not_gt (Nat.find_min ex (show d < k by omega))
  rw [hd,Nat.cast_succ] at upper
  exact ⟨d,by exact_mod_cast (show (0 : ℝ) < d by linarith),by linarith,by linarith,
    by linarith [Nat.cast_nonneg (α := ℝ) d]⟩

end MatrixMortality.TurnGap
