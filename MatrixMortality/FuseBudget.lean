import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paying for arbitrary reciprocal gaps

A potential close to the denominator lets small payments buy
strictly more than their nominal value. This bounds the total
credit, even when the budget is imposed only at the very end.
-/

namespace MatrixMortality.FuseBudget

/-- Height on the positive cone. -/
def gauge (a b : ℚ) : ℚ :=
  min (1003*b/1000) (min ((a+999*b)/1000) ((2*a+b)/3))

variable {a b c r : ℚ}

theorem bounds (ha : 0 < a) (hb : 0 < b) :
    b/3 ≤ gauge a b ∧ gauge a b ≤ 1003*b/1000 := by
  refine ⟨le_min ?_ (le_min ?_ ?_), min_le_left _ _⟩ <;> linarith

private theorem right (a b : ℚ) : gauge a b ≤ (a+999*b)/1000 :=
  min_le_of_right_le (min_le_left _ _)

private theorem left (a b : ℚ) : gauge a b ≤ (2*a+b)/3 :=
  min_le_of_right_le (min_le_right _ _)

/-- A pair of gaps 82,0, after division by the largest possible content. -/
theorem pair (ha : 0 < a) (hb : 0 < b) :
    gauge a b ≤ gauge ((6720*a+4305*b)/11025) ((2624*a+8401*b)/11025) := by
  rcases le_total a b with le | ge
  · refine le_min ?_ (le_min ?_ ?_) <;> linarith only [left a b, le, ha]
  · refine le_min ?_ (le_min ?_ ?_) <;> linarith only [right a b, ge, hb]

/-- The small prices gain a little, including at the corner a=b. -/
theorem single (hb : 0 < b) (low : 1/129 ≤ r) (cap : r ≤ 1)
    (rate : r ≤ 1003*c/1000) (angle : r ≤ (1+999*c)/1000) :
    r * gauge a b ≤ gauge b (c*b + 64*(a-b)/13545) := by
  have rpos : 0 ≤ r := by linarith only [low]
  have corner₀ := mul_le_mul_of_nonneg_right rate hb.le
  have corner₁ := mul_le_mul_of_nonneg_right angle hb.le
  have corner₂ := mul_le_mul_of_nonneg_right cap hb.le
  rcases le_total a b with le | ge
  · have h := mul_le_mul_of_nonneg_left (left a b) rpos
    have tilt := mul_le_mul_of_nonneg_right low (sub_nonneg.mpr le)
    refine le_min ?_ (le_min ?_ ?_) <;>
      linarith only [h, tilt, le, corner₀, corner₁, corner₂]
  · have h := mul_le_mul_of_nonneg_left (right a b) rpos
    have tilt := mul_le_mul_of_nonneg_right cap (sub_nonneg.mpr ge)
    refine le_min ?_ (le_min ?_ ?_) <;>
      linarith only [h, tilt, ge, corner₀, corner₁, corner₂]

/-- A gap beyond 210 can earn credit without being paired. -/
theorem long (ha : 0 < a) (hb : 0 < b) (big : 1 ≤ c) :
    (1+(c-1)/4)*gauge a b ≤ gauge b (c*b + 64*(a-b)/13545) := by
  have step := single (a := a) (c := 1) (r := 1) hb
    (by norm_num) le_rfl (by norm_num) (by norm_num)
  have cap := mul_le_mul_of_nonneg_left (bounds ha hb).2 (sub_nonneg.mpr big)
  have tilt := mul_le_mul_of_nonneg_right big hb.le
  have h := le_min_iff.mp step
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp h.2
  refine le_min ?_ (le_min ?_ ?_) <;> linarith only [h.1, h₁, h₂, cap, tilt]

/-- Price 105+64j for the consecutive gaps 211,j, discounted only
when the second run is very long. -/
theorem pulse (ha : 0 < a) (hb : 0 < b) (base : 105 ≤ c)
    (cap : r ≤ c) (pos : 0 ≤ r) (large : c ≤ 64000 ∨ 1003*r ≤ 1000*c) :
    r * gauge a b ≤ gauge ((c-64)*b+64*a) (c*b+64*a) := by
  have pay : r * gauge a b ≤ c*b+64*(a-b) := by
    have corner := mul_le_mul_of_nonneg_right cap hb.le
    rcases le_total a b with le | ge
    · have h := mul_le_mul_of_nonneg_left (left a b) pos
      have x := mul_le_mul_of_nonneg_right base (sub_nonneg.mpr le)
      have y := mul_le_mul_of_nonneg_right cap (show 0 ≤ 2*a+b by linarith)
      linarith only [h,x,y,le]
    · rcases large with small | big
      · have h := mul_le_mul_of_nonneg_left (right a b) pos
        have x := mul_le_mul_of_nonneg_right (cap.trans small) (sub_nonneg.mpr ge)
        linarith only [h,x,corner]
      · have h := mul_le_mul_of_nonneg_left (bounds ha hb).2 pos
        have x := mul_le_mul_of_nonneg_right big hb.le
        linarith only [h,x,ge]
  have slope := mul_le_mul_of_nonneg_right base hb.le
  refine le_min ?_ (le_min ?_ ?_) <;> linarith only [pay,slope,hb,ha]

private theorem boost : 129 ≤ (1003/1000 : ℚ)^1800 := by
  have lower : 4/3 ≤ (1003/1000 : ℚ)^100 := by norm_num
  calc
    _ ≤ (4/3 : ℚ)^18 := by norm_num
    _ ≤ ((1003/1000 : ℚ)^100)^18 := pow_le_pow_left₀ (by norm_num) lower _
    _ = _ := (pow_mul _ 100 18).symm

private theorem cushion : (1003/1000 : ℚ)^3600 ≤ 64000 := by
  have upper : (1003/1000 : ℚ)^100 ≤ 27/20 := by norm_num
  calc
    _ = ((1003/1000 : ℚ)^100)^36 := pow_mul _ 100 36
    _ ≤ (27/20 : ℚ)^36 := pow_le_pow_left₀ (by positivity) upper _
    _ ≤ _ := by norm_num

/-- At a discount the guaranteed factor r still pays c to a
slightly smaller power. -/
theorem loss (low : 1/129 ≤ c) (cap : c ≤ 1)
    (price : r = min (1003*c/1000) ((1+999*c)/1000)) :
    c^3598 ≤ r^3600 := by
  have pos : 0 < c := by linarith only [low]
  have key : 1/c ≤ (r/c)^1800 := by
    rw [price]
    rcases le_total (1003*c/1000) ((1+999*c)/1000) with le | ge
    · rw [min_eq_left le, show 1003*c/1000/c = 1003/1000 by field_simp]
      exact le_trans ((div_le_iff₀ pos).mpr (by linarith only [low])) boost
    · rw [min_eq_right ge, show (1+999*c)/1000/c = 1+(1/c-1)/1000 by field_simp; ring]
      have lo : 1 ≤ 1/c := (le_div_iff₀ pos).mpr (by linarith only [cap])
      refine le_trans ?_ (one_add_mul_le_pow (show -2 ≤ (1/c-1)/1000 by
        linarith only [lo]) 1800)
      push_cast
      linarith only [lo]
  rw [div_pow, div_le_div_iff₀ pos (by positivity)] at key
  have bound : c^1799 ≤ r^1800 := by
    refine (mul_le_mul_iff_left₀ pos).mp ?_
    rw [← pow_succ]
    simpa using key
  calc
    _ = (c^1799)^2 := pow_mul c 1799 2
    _ ≤ (r^1800)^2 := pow_le_pow_left₀ (by positivity) bound _
    _ = _ := (pow_mul r 1800 2).symm

/-- Long pulses pay for one more copy of their price than small
gaps cost. -/
theorem gain (base : 105 ≤ c)
    (price : r = if c ≤ 64000 then c else 1000*c/1003) :
    c^3599 ≤ r^3600 := by
  have pos : 0 < c := by linarith only [base]
  rw [price]
  split
  · exact pow_le_pow_right₀ (by linarith only [base]) (by decide)
  · rename_i large
    rw [show 1000*c/1003 = c/(1003/1000) by ring, div_pow,
      le_div_iff₀ (by positivity), show c^3600 = c^3599*c from pow_succ c 3599]
    exact mul_le_mul_of_nonneg_left (cushion.trans (le_of_not_ge large)) (by positivity)

/-- The two exponents record a margin on both sides of any cut. -/
structure Bill (x y s : ℚ) : Prop where
  start : 0 < x
  finish : 0 < y
  price : 0 < s
  debit : x^3600 * s^3598 ≤ y^3600
  credit : x^3600 * s^3599 ≤ y^3600

variable {x y z s t k : ℚ}

theorem Bill.append (first : Bill x y s) (next : Bill y z t) :
    Bill x z (s*t) := by
  have join (i : ℕ) (p : x^3600 * s^i ≤ y^3600) (q : y^3600 * t^i ≤ z^3600) :
      x^3600 * (s*t)^i ≤ z^3600 := by
    rw [mul_pow, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right p (pow_nonneg next.price.le i)).trans q
  exact ⟨first.start, next.finish, mul_pos first.price next.price,
    join _ first.debit next.debit, join _ first.credit next.credit⟩

/-- A bound on the final deficit alone controls the height at
every earlier cut. No bound on intermediate deficits is assumed. -/
theorem Bill.peak (first : Bill x y s) (next : Bill y z t)
    (allow : 1 ≤ k) (paid : 1 ≤ k*(s*t)) :
    y ≤ k*z * (k*z/x)^3598 := by
  have hx := first.start
  have hy := next.start
  have hz := next.finish
  have hs := first.price
  have hk : 0 < k := by linarith only [allow]
  have after : y^3600 ≤ (k*z)^3600 * s^3598 := calc
    _ ≤ y^3600 * (k*(s*t))^3598 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ paid)
    _ = y^3600 * t^3598 * k^3598 * s^3598 := by
      rw [mul_pow, mul_pow]
      ac_rfl
    _ ≤ z^3600 * k^3600 * s^3598 := by
      have kt := pow_le_pow_right₀ allow (show 3598 ≤ 3600 by decide)
      have ht := next.price
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul next.debit kt (by positivity) (by positivity)) (by positivity)
    _ = _ := by rw [mul_comm (z^3600), mul_pow]
  have cap : s ≤ (k*z/x)^3600 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    refine (mul_le_mul_iff_left₀ (pow_pos hs 3598)).mp ?_
    calc
      _ = x^3600 * s^3599 := by rw [pow_succ s 3598]; ac_rfl
      _ ≤ _ := first.credit.trans after
  refine le_of_pow_le_pow_left₀ (show 3600 ≠ 0 by decide) (by positivity) ?_
  calc
    _ ≤ _ := after
    _ ≤ (k*z)^3600 * ((k*z/x)^3600)^3598 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le cap _) (by positivity)
    _ = _ := by rw [← pow_mul, Nat.mul_comm, pow_mul, mul_pow (k*z) _]

end MatrixMortality.FuseBudget
