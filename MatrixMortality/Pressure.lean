import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Counting rational points in binary cylinders

At scale x a closed cylinder costs one point. At the depth limit
an open cylinder costs at most 1+x. Split the budget in rational
shares, using only integer powers to compare pressure exponents.
-/

namespace MatrixMortality.Pressure

/-- A tree with depth budget d, root scale x and cost c. -/
inductive Cover (l r : ℚ) : ℕ → ℚ → ℚ → Prop
  | close {d x} : x < 1 → Cover l r d x 1
  | limit {x} : Cover l r 0 x (1+x)
  | fork {d x a b} : 1 ≤ x → Cover l r d (x*l) a → Cover l r d (x*r) b →
      Cover l r (d+1) x (a+b)

/-- At the root or a child of an open cylinder, the scale is at
least m. Each closed leaf therefore takes at least a unit of budget. -/
theorem budget {l r m u v x z c : ℚ} {p q d : ℕ}
    (tree : Cover l r d x c) (pos : 0 < m) (small : m ≤ 1)
    (left : m ≤ l) (right : m ≤ r)
    (u₀ : 0 ≤ u) (v₀ : 0 ≤ v) (share : u+v = 1)
    (L : l^p ≤ u^q) (R : r^p ≤ v^q) (exponents : p ≤ q) (hq : q ≠ 0)
    (start : m ≤ x) (credit : 0 ≤ z) (enough : x^p ≤ (m*z)^q) :
    c ≤ z + x*(l+r)^d := by
  have hl := pos.trans_le left
  have hr := pos.trans_le right
  have unit {x z : ℚ} (hx : m ≤ x) (hz : 0 ≤ z) (h : x^p ≤ (m*z)^q) : 1 ≤ z := by
    have h₁ := pow_le_pow_of_le_one pos.le small exponents
    have h₂ := h₁.trans ((pow_le_pow_left₀ pos.le hx p).trans h)
    exact (mul_le_mul_iff_right₀ pos).mp (by
      rw [mul_one]
      exact le_of_pow_le_pow_left₀ hq (mul_nonneg pos.le hz) h₂)
  induction tree generalizing z with
  | @close d x _ =>
    have hx := pos.trans_le start
    exact (unit start credit enough).trans (le_add_of_nonneg_right (by positivity))
  | limit =>
    rw [pow_zero, mul_one]
    exact add_le_add (unit start credit enough) le_rfl
  | @fork d x a b split _ _ ihl ihr =>
    have child {s w : ℚ} (hs : 0 ≤ s) (hw : s^p ≤ w^q) :
        (x*s)^p ≤ (m*(z*w))^q := by
      rw [mul_pow, ← mul_assoc, mul_pow (m*z)]
      exact mul_le_mul enough hw (pow_nonneg hs _) (pow_nonneg (mul_nonneg pos.le credit) _)
    have a₁ := ihl (left.trans (le_mul_of_one_le_left hl.le split))
      (mul_nonneg credit u₀) (child hl.le L)
    have b₁ := ihr (right.trans (le_mul_of_one_le_left hr.le split))
      (mul_nonneg credit v₀) (child hr.le R)
    refine (add_le_add a₁ b₁).trans_eq ?_
    rw [add_add_add_comm, ← mul_add, share, mul_one, ← add_mul, ← mul_add,
      pow_succ', mul_assoc]

/-- Height-peak cylinders, with the residual cost at dyadic depth. -/
theorem peak {d : ℕ} {x c z : ℚ}
    (tree : Cover (63/169) (7/81) d x c)
    (start : 1 ≤ x) (credit : 0 ≤ z) (enough : x^11 ≤ (z/12)^25) :
    c ≤ z + x*(63/169+7/81)^d ∧ (63/169+7/81 : ℚ)^25 * 2^28 < 1 := by
  have power : x^11 ≤ (1/12*z)^25 := by
    rw [mul_comm _ z, ← div_eq_mul_one_div]
    exact enough
  exact ⟨budget (m := 1/12) (u := 13/20) (v := 7/20) (p := 11) (q := 25)
    tree (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (le_trans (by norm_num) start) credit power, by norm_num⟩

/-- Real and dyadic contraction for the two affine letters. -/
theorem shell {d : ℕ} {x c z : ℚ}
    (tree : Cover (1/3) (3/5) d x c)
    (start : 1 ≤ x) (credit : 0 ≤ z) (enough : x^91 ≤ (z/3)^100) :
    c ≤ z + x*(14/15)^d := by
  rw [show (14/15 : ℚ) = 1/3+3/5 by norm_num]
  have power : x^91 ≤ (1/3*z)^100 := by
    rw [mul_comm _ z, ← div_eq_mul_one_div]
    exact enough
  exact budget (m := 1/3) (u := 37/100) (v := 63/100) (p := 91) (q := 100)
    tree (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (le_trans (by norm_num) start) credit power

end MatrixMortality.Pressure
