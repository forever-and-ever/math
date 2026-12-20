import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Return windows of a two-step walk

Slide a window of width r+s along a periodic height path with steps
+r and -s. Its displacement is a multiple of r+s and changes by at
most r+s. Without a zero all windows would have the same strict sign.
-/

namespace MatrixMortality.HeightLoop

variable {r s n : ℕ} {h : ℕ → ℤ}

/-- Both increments are congruent to r modulo r+s. -/
def Steps (r s : ℕ) (h : ℕ → ℤ) : Prop :=
  ∀ i, h (i+1) = h i + r ∨ h (i+1) = h i - s

private theorem Steps.multiple (step : Steps r s h) (i : ℕ) :
    ∃ k : ℤ, h (i + (r+s)) - h i = (r+s : ℤ) * k := by
  have run (m : ℕ) : ∃ j : ℤ, h (i+m) - h i = (m : ℤ)*r - (r+s : ℤ)*j := by
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨j, hj⟩ := ih
      rw [← Nat.add_assoc, Nat.cast_succ]
      rcases step (i+m) with up | down
      · exact ⟨j, by linarith⟩
      · exact ⟨j+1, by linarith⟩
  obtain ⟨j, hj⟩ := run (r+s)
  exact ⟨r-j, by rw [hj, Nat.cast_add, mul_sub]⟩

private theorem drift {w : ℕ} (period : ∀ i, h (i+n) = h i) (hn : 0 < n)
    (sign : ∀ i, h i < h (i+w)) : False := by
  have returns (k : ℕ) : h (k*n) = h 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, period, ih]
  have grows (k : ℕ) : h 0 < h (k.succ*w) := by
    induction k with
    | zero => simpa using sign 0
    | succ k ih =>
      rw [Nat.succ_mul]
      exact ih.trans (sign _)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have lt := grows k
  rw [Nat.mul_comm, returns] at lt
  exact lt.false

private theorem rise (step : Steps r s h) (period : ∀ i, h (i+n) = h i)
    (hn : 0 < n) (width : 0 < r+s) (start : h 0 < h (r+s))
    (never : ∀ i, h i ≠ h (i+(r+s))) : False := by
  refine drift (w := r+s) period hn ?_
  intro i
  induction i with
  | zero => simpa using start
  | succ i ih =>
    have gap : h i + (r+s : ℤ) ≤ h (i+(r+s)) := by
      obtain ⟨k, hk⟩ := step.multiple i
      have pos : 0 < (r+s : ℤ) := by omega
      have hk₁ : 1 ≤ k := by
        by_contra! small
        have hneg := mul_nonpos_of_nonneg_of_nonpos pos.le (show k ≤ 0 by omega)
        omega
      have jump := Int.mul_le_mul_of_nonneg_left hk₁ pos.le
      rw [mul_one] at jump
      omega
    have ne := never (i+1)
    have next := step (i+(r+s))
    rw [show i+(r+s)+1 = i+1+(r+s) by omega] at next
    rcases step i with up | down <;> rcases next with u | d <;> omega

/-- Every nonempty closed two-step walk has a cyclic window of length
r+s with equal endpoints, including when the two steps are not coprime. -/
theorem window (step : Steps r s h) (period : ∀ i, h (i+n) = h i)
    (hn : 0 < n) (width : 0 < r+s) : ∃ i, h i = h (i+(r+s)) := by
  by_contra! never
  rcases lt_or_gt_of_ne (show h 0 ≠ h (r+s) by simpa using never 0) with up | down
  · exact rise step period hn width up never
  · have flip : Steps s r (fun i => -h i) := by
      intro i
      rcases step i with u | d <;> dsimp <;> omega
    exact rise flip (fun i => congrArg Neg.neg (period i)) hn (by omega)
      (by rw [Nat.add_comm s r]; exact neg_lt_neg down)
      (fun i => by rw [Nat.add_comm s r]; exact mt neg_inj.mp (never i))

/-- In a simple cycle, every cyclic block shorter than the period
has different endpoints. -/
theorem short (step : Steps r s h) (period : ∀ i, h (i+n) = h i)
    (hn : 0 < n) (width : 0 < r+s)
    (simple : ∀ i j, 0 < j → j < n → h i ≠ h (i+j)) : n ≤ r+s := by
  obtain ⟨i, eq⟩ := window step period hn width
  exact le_of_not_gt (fun big => simple i (r+s) width big eq)

end MatrixMortality.HeightLoop
