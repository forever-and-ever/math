import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two dilations and a countdown

On the ray from one to infinity, use X and Y as clocks. Z occurs only
as a fixed factor. Changing register base on each side of a tested
intermediate vertex forces a trade of p−1 units for p.
-/

namespace MatrixMortality.ClockMint

/-- First clock. -/
def X (x : ℚ) : ℚ := 3/2*x

/-- Second clock. -/
def Y (x : ℚ) : ℚ := 2*x

/-- Countdown letter. -/
def Z (x : ℚ) : ℚ := (x+2)/3

/-- Base at the intermediate vertex of a trade. -/
def gear (p : ℕ) : ℚ := 3^p/2

private theorem factors (a b c d : ℕ) :
    (3:ℚ)^a*2^b = 3^c*2^d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have eq : (3:ℕ)^a*2^b = 3^c*2^d := by exact_mod_cast h
    have read (n m : ℕ) : ((3:ℕ)^n*2^m).factorization =
        n • Finsupp.single 3 1 + m • Finsupp.single 2 1 := by
      rw [Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_pow, Nat.factorization_pow, Nat.prime_three.factorization,
        Nat.prime_two.factorization]
    have count := (read a b).symm.trans ((congrArg Nat.factorization eq).trans (read c d))
    constructor
    · simpa [Finsupp.single_eq_of_ne (by decide : (3:ℕ) ≠ 2)] using
        congrArg (fun f : ℕ →₀ ℕ => f 3) count
    · simpa [Finsupp.single_eq_of_ne (by decide : (2:ℕ) ≠ 3)] using
        congrArg (fun f : ℕ →₀ ℕ => f 2) count
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem debit (n k : ℕ) : X^[k] (3^n) = 3^(n+k)/2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Nat.add_succ, pow_succ, pow_succ 2, X]
    ring

private theorem credit (p m k : ℕ) : Y^[k] (gear p ^ m) = 3^(p*m)*2^k/2^m := by
  induction k with
  | zero => simp [gear, pow_mul, div_pow]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ 2, Y]
    ring

/-- The first check forces the old index and the first repetition count. -/
theorem withdraw (p n m k : ℕ) :
    X^[k] (3^n) = gear p ^ m ↔ n + m = p*m ∧ k = m := by
  rw [debit, gear, div_pow, ← pow_mul, div_eq_div_iff (by positivity) (by positivity),
    factors]
  omega

/-- The second check forces the new index and the other repetition count. -/
theorem deposit (p n m k : ℕ) :
    Y^[k] (gear p ^ m) = 3^n ↔ n = p*m ∧ k = m := by
  rw [credit, div_eq_iff (by positivity), factors, eq_comm (a := n)]

private theorem exit (n k : ℕ) : Z^[k] (X (Z (3^n))) = 1 + 3^n/(2*3^k) := by
  induction k with
  | zero => simp only [Function.iterate_zero_apply, X, Z, pow_zero]; ring
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ 3 k, Z]
    ring

/-- From the halt vertex every index reaches the same target in exactly
its own number of countdown steps. -/
theorem countdown (n k : ℕ) : Z^[k] (X (Z (3^n))) = 3/2 ↔ n = k := by
  rw [exit]
  have h : 1 + (3:ℚ)^n/(2*3^k) = 3/2 ↔ (3:ℚ)^n = 3^k := by
    field_simp
    constructor <;> intro e <;> linarith
  exact h.trans (pow_right_injective₀ (by norm_num : 0 < (3:ℚ)) (by norm_num)).eq_iff

end MatrixMortality.ClockMint
