import MatrixMortality.ReturnFilm
import MatrixMortality.ReturnPascal

/-!
# Bounds for shifts and for delayed feedback

At each precision, the right side of the recurrence uses the unknown
series only at strictly smaller precision. The bounds may consequently
be chosen before either scale.
-/

namespace MatrixMortality.ReturnHinge

open ReturnSpelling

variable {q x y z t : ℚ} {s : Place q} {n m k B : ℕ} {p r u : Jet}

namespace Film

theorem push (h : Film s B n x p) (k : ℕ) :
    Film s B (k+n) (q^k*x) (delay k p) := by
  induction k with
  | zero =>
    rw [pow_zero,one_mul,Nat.zero_add]
    exact h.change (by intro j _; simp [delay])
  | succ k ih =>
    have step : skip (delay (k+1) p) = delay k p := by
      funext j
      simp [skip,delay]
    have add := Film.next (p := delay (k+1) p)
      (show (delay (k+1) p 0).natAbs ≤ B by simp [delay]) (step.symm ▸ ih)
    simpa only [delay,show ¬k+1 ≤ 0 by omega,if_false,Int.cast_zero,zero_add,
      pow_succ',mul_assoc,Nat.succ_add] using add

theorem shift (h : Film s B n x p) (small : |q| ≤ 1/2) (k : ℕ) (le : m ≤ k+n) :
    Film s (2*B) m (q^k*x) (delay k p) := (h.push k).lower small le

theorem error (ht : t ∈ s.ring) (bt : |t| ≤ B) (small : |q| ≤ 1/2) (le : m ≤ k) :
    Film s (2*B) m (q^k*t) (fun _ => 0) := by
  have h : Film s B 0 t (fun _ => 0) := .endAt _ ht bt
  exact (h.shift small k le).change (fun j _ => by simp [delay])

theorem zero (n : ℕ) : Film s 0 n 0 (fun _ => 0) := by
  induction n with
  | zero => exact .endAt _ s.ring.zero_mem (by simp)
  | succ n ih =>
    simpa only [Int.cast_zero,mul_zero,add_zero] using
      Film.next (p := fun _ => 0) (by decide) ih

theorem const (a : ℤ) (n : ℕ) : Film s a.natAbs n a (fun i => if i = 0 then a else 0) := by
  cases n with
  | zero => exact .endAt _ (s.cast _) (int_cap le_rfl)
  | succ n =>
    have tail := (zero (s := s) n).relax (Nat.zero_le a.natAbs)
    have look : skip (fun i => if i = 0 then a else 0) = fun _ => 0 := by
      funext i
      simp [skip]
    simpa only [if_true,mul_zero,add_zero] using
      Film.next (x := 0) (p := fun i => if i = 0 then a else 0) le_rfl (look.symm ▸ tail)

end Film

/-- Precision budget for the three-shift recurrence. -/
def cascade (B : ℕ) : ℕ → ℕ
  | 0 => B
  | n+1 => 6*cascade B n + 12*B

theorem cascade_ge (B n : ℕ) : B ≤ cascade B n := by
  cases n with
  | zero => exact le_rfl
  | succ n => rw [cascade]; omega

/-- Recover a coefficient table from a one-step signed-power recurrence. -/
theorem cascade_film (small : |q| ≤ 1/2) (h : Film s B 37 y p)
    (mem : x ∈ s.ring) (cap : |x| ≤ B) (tail : t ∈ s.ring) (size : |t| ≤ B)
    (choice : z = x ∧ u = r ∨ z = y ∧ u = p)
    (eq : x+y = q^7*(x+y) + q^8*z + q^37*t)
    (recurs : ∀ i < 37, r i + p i = delay 7 (fun j => r j+p j) i + delay 8 u i)
    (le : n ≤ 37) : Film s (cascade B n) n x r := by
  induction n with
  | zero => exact .endAt _ mem cap
  | succ n ih =>
    have prior := ih (by omega)
    have left := (prior.add (h.lower small (show n ≤ 37 by omega))).shift
      small 7 (show n+1 ≤ 7+n by omega)
    have mid : Film s (2*cascade B n+2*B) n z u := by
      rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact prior.relax (by omega)
      · exact (h.lower small (by omega)).relax (by omega)
    have right := mid.shift small 8 (show n+1 ≤ 8+n by omega)
    have last := Film.error tail size small le
    have result := (((left.add right).add last).sub (h.lower small le))
    rw [← eq,add_sub_cancel_right] at result
    refine (result.change (r := r) ?_).relax ?_
    · intro i hi
      rw [← recurs i (by omega)]
      ring
    · rw [cascade]
      omega

end MatrixMortality.ReturnHinge
