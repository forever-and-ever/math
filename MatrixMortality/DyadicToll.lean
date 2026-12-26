import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Paying for the last translated step at each level

A block has one more inverse contraction than inverse expansion.
If it contains d translated steps, the last contributes at least
2^(d-1) to its forward offset. A bounded integer credit limits how
often d can exceed the binary valuation m of the denominator.
-/

namespace MatrixMortality.DyadicToll

variable {m k v r d : ℕ} {T ρ x y : ℝ}

/-- One unit of credit represents one factor of two in the starting
point. Zero requires no lower bound. -/
def Credit (m : ℕ) (T x : ℝ) (r : ℕ) : Prop :=
  r ≤ m ∧ (0 < r → T*2^r ≤ 2^m*x)

/-- A sequence of unit-excess blocks, with k levels and v translations.
The scale is fixed by (1−ρ)T = 2^m/2. -/
inductive Chain (m : ℕ) (T ρ : ℝ) : ℝ → ℕ → ℕ → Prop where
  | stop (x : ℝ) : Chain m T ρ x 0 0
  | block {x y : ℝ} {d k v : ℕ} (cap : x < 2*T) (pos : 0 ≤ y)
      (cost : 0 < d → 2^d*((1-ρ)*T+ρ*y) ≤ 2^m*x)
      (tail : Chain m T ρ y k v) : Chain m T ρ x (k+1) (d+v)

private theorem floor (zero : 0 ≤ ρ) (one : ρ ≤ 1) (tp : 0 < T)
    (scale : 2*((1-ρ)*T) = 2^m) (room : 2*T ≤ (2:ℝ)^m*2^m)
    (pos : 0 ≤ y) (past : Credit m T y r) :
    T*2^r ≤ 2^m*((1-ρ)*T+ρ*y) := by
  rcases Nat.eq_zero_or_pos r with empty | full
  · have free : 0 ≤ (2:ℝ)^m*(ρ*y) := mul_nonneg (by positivity) (mul_nonneg zero pos)
    have width := congrArg (fun u : ℝ => 2^m*u) scale
    rw [empty, pow_zero]
    linarith only [width, room, free]
  · have small : (2 : ℝ)^r ≤ 2^m := pow_le_pow_right₀ (by norm_num) past.1
    have high := mul_le_mul_of_nonneg_left (past.2 full) zero
    have low := mul_le_mul_of_nonneg_left small
      (mul_nonneg (sub_nonneg.mpr one) tp.le)
    linarith only [high, low]

/-- A block passes back the unpaid translations without ever
needing a credit above m. -/
theorem charge (zero : 0 ≤ ρ) (one : ρ ≤ 1) (tp : 0 < T)
    (scale : 2*((1-ρ)*T) = 2^m) (room : 2*T ≤ (2:ℝ)^m*2^m)
    (cap : x < 2*T) (pos : 0 ≤ y)
    (cost : 0 < d → 2^d*((1-ρ)*T+ρ*y) ≤ 2^m*x)
    (past : Credit m T y r) : Credit m T x (d+r-m) := by
  rcases le_or_gt (d+r) m with cheap | dear
  · exact ⟨by omega, fun positive => by omega⟩
  have credit := past.1
  have dp : 0 < d := by omega
  have base := floor zero one tp scale room pos past
  have price := mul_le_mul_of_nonneg_left (cost dp) (show (0:ℝ) ≤ 2^m by positivity)
  have paid := mul_le_mul_of_nonneg_left base (show (0:ℝ) ≤ 2^d by positivity)
  have bank : T*2^(d+r-m) ≤ 2^m*x := by
    refine le_of_mul_le_mul_left ?_ (show (0:ℝ) < 2^m by positivity)
    calc
      2^m * (T*2^(d+r-m)) = T*2^(m+(d+r-m)) := by
        rw [pow_add]
        ring
      _ = T*2^(d+r) := by rw [Nat.add_sub_of_le dear.le]
      _ ≤ 2^m * (2^m*x) := by
        rw [pow_add]
        linarith only [price, paid]
  refine ⟨?_, fun _ => bank⟩
  by_contra! large
  have jump : (2:ℝ)^(m+1) ≤ 2^(d+r-m) := pow_le_pow_right₀ (by norm_num) large
  have upper := mul_lt_mul_of_pos_left cap (show (0:ℝ) < 2^m by positivity)
  have step : (2:ℝ)^m*2 ≤ 2^(d+r-m) := by simpa only [pow_succ] using jump
  linarith only [bank, upper, mul_le_mul_of_nonneg_left step tp.le]

/-- At most m translations overall can escape the level budget. -/
theorem bound (zero : 0 ≤ ρ) (one : ρ ≤ 1) (tp : 0 < T)
    (scale : 2*((1-ρ)*T) = 2^m) (room : 2*T ≤ (2:ℝ)^m*2^m)
    (path : Chain m T ρ x k v) : v ≤ m*k+m := by
  suffices ∃ r, Credit m T x r ∧ v ≤ m*k+r by
    obtain ⟨r,credit,cost⟩ := this
    exact cost.trans (Nat.add_le_add_left credit.1 _)
  induction path with
  | stop x => exact ⟨0, ⟨Nat.zero_le _, fun impossible => by omega⟩, Nat.zero_le _⟩
  | @block x y d k v cap pos cost _ ih =>
    obtain ⟨r,credit,spent⟩ := ih
    refine ⟨_, charge zero one tp scale room cap pos cost credit, ?_⟩
    rw [Nat.mul_add, Nat.mul_one]
    omega

/-- A segment of inverse search. The counts are in order U,V;
the paths are assembled from the initial inverse step. -/
inductive Walk (a : ℝ) : ℝ → ℝ → ℕ → ℕ → Prop where
  | stop (x : ℝ) : Walk a x x 0 0
  | rise {x y : ℝ} {i j : ℕ} : Walk a x y i j → Walk a (a*x) y (i+1) j
  | fall {x y : ℝ} {i j : ℕ} : Walk a x y i j → Walk a (2/a*x+1) y i (j+1)

variable {a : ℝ} {i j : ℕ}

private theorem slope (live : 0 < a) (walk : Walk a x y i j) :
    a^i*(2/a)^j*y ≤ x := by
  induction walk with
  | stop => simp
  | rise _ ih =>
    simpa only [pow_succ', mul_assoc] using mul_le_mul_of_nonneg_left ih live.le
  | @fall b c u w _ ih =>
    calc
      _ = 2/a*(a^u*(2/a)^w*c) := by rw [pow_succ]; ring
      _ ≤ 2/a*b := mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ 2/a*b+1 := by linarith

/-- The last translated letter in a cut block occurs at height
i−j ≤ 0, then j+2−i contractions complete the excess of one. -/
theorem last (live : 0 < a) (small : a ≤ 1) (low : i ≤ j)
    (scale : 2*((1-ρ)*T) = 2^m) (ratio : ρ = 2^m*a)
    (walk : Walk a x (2/a * (a^(j+2-i)*y) + 1) i j) :
    2^(j+1)*((1-ρ)*T+ρ*y) ≤ 2^m*x := by
  have width : a^j ≤ a^i := pow_le_pow_of_le_one live.le small low
  have pay : (2:ℝ)^j ≤ a^i*(2/a)^j := by
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right width (by positivity)
  have term : a^i*(2/a)^j*(2/a * (a^(j+2-i)*y)) = 2^(j+1)*a*y := by
    calc
      _ = a^(i+(j+2-i))*(2/a)^(j+1)*y := by rw [pow_add, pow_succ]; ring
      _ = 2^(j+1)*a*y := by
        rw [Nat.add_sub_of_le (show i ≤ j+2 by omega), pow_succ a (j+1), div_pow]
        field_simp
  have bound : (2:ℝ)^j + 2^(j+1)*a*y ≤ x := by
    calc
      _ ≤ a^i*(2/a)^j + a^i*(2/a)^j*(2/a * (a^(j+2-i)*y)) := by
        rw [term]
        exact add_le_add_left pay _
      _ ≤ x := by simpa only [mul_add, mul_one, add_comm] using slope live walk
  calc
    _ = 2^m*(2^j + 2^(j+1)*a*y) := by
      rw [pow_succ]
      linear_combination 2^j * scale + (2^j*2*y) * ratio
    _ ≤ _ := mul_le_mul_of_nonneg_left bound (by positivity)

end MatrixMortality.DyadicToll
