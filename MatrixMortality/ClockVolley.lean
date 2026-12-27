import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Independent runs for a single concave exit

The two schedules use four and six reciprocal rows. Once the last
denominator is normalized to one, compare the earliest occupied
positions, using the prescribed residues to break ties.
-/

namespace MatrixMortality.ClockVolley

/-- The scale of one tick. -/
def X (i : ℕ) : ℚ := (1/64)^i

/-- The value is within a factor two of the mark at position i. -/
def Near (i : ℕ) (x : ℚ) : Prop := X i / 2 ≤ x ∧ x ≤ 2*X i

/-- A denominator normalized at the last row. -/
def Funded (x : ℚ) : Prop := 1/2 ≤ x ∧ x ≤ 2

/-- The exponent is in the class of minus k modulo eleven. -/
abbrev Slot (k i : ℕ) : Prop := (i+k)%11 = 0

variable {i j m n : ℕ} {x y z : ℚ}

private theorem pos (k : ℕ) : 0 < X k := pow_pos (by norm_num : (0:ℚ) < 1/64) k

private theorem plus (i j : ℕ) : X (i+j) = X i * X j := pow_add _ _ _

private theorem gap (lt : i < j) : 64*X j ≤ X i := by
  have le : X j ≤ X (i+1) := pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 1/64)
    (by norm_num) lt
  have cut : X (i+1) = X i * (1/64) := pow_succ _ _
  linarith only [le, cut]

private theorem narrow (lt : 0 < i) : X i ≤ 1/64 := by
  have unit : X 0 = 1 := pow_zero _
  linarith only [gap lt, unit]

private theorem collapse {c : ℚ} (bill : X i * c = X j)
    (hc : Funded c) : i = j ∧ c = 1 := by
  have eq : i = j := by
    rcases lt_trichotomy i j with lt | same | gt
    · linarith only [gap lt, bill, mul_le_mul_of_nonneg_left hc.1 (pos i).le, pos i]
    · exact same
    · linarith only [gap gt, bill, mul_le_mul_of_nonneg_left hc.2 (pos i).le, pos j]
  exact ⟨eq, mul_left_cancel₀ (pos i).ne' (bill.trans (by rw [mul_one, eq]))⟩

private def Weight (i : ℕ) (x : ℚ) (k : ℚ) := X i / 2 ≤ x ∧ x ≤ k*X i

private theorem unit (i : ℕ) : Weight i (X i) 1 := by
  exact ⟨by linarith only [pos i], (one_mul _).ge⟩

private theorem load (i : ℕ) {c : ℚ} (h : Funded c) : Weight i (X i*c) 2 := by
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left h.1 (pos i).le],
    by linarith only [mul_le_mul_of_nonneg_left h.2 (pos i).le]⟩

namespace Weight

variable {a b : ℚ}

private theorem add (hx : Weight i x a) (hy : Weight j y b) :
    Weight (min i j) (x+y) (a+b) := by
  have ha : 0 ≤ a := nonneg_of_mul_nonneg_left
    ((half_pos (pos i)).le.trans (hx.1.trans hx.2)) (pos i)
  have hb : 0 ≤ b := nonneg_of_mul_nonneg_left
    ((half_pos (pos j)).le.trans (hy.1.trans hy.2)) (pos j)
  rcases le_total i j with le | ge
  · rw [min_eq_left le]
    have sub : X j ≤ X i := pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 1/64)
      (by norm_num) le
    exact ⟨by linarith only [hx.1, hy.1, pos j],
      by linarith only [hx.2, hy.2, mul_le_mul_of_nonneg_left sub hb]⟩
  · rw [min_eq_right ge]
    have sub : X i ≤ X j := pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 1/64)
      (by norm_num) ge
    exact ⟨by linarith only [hx.1, hy.1, pos i],
      by linarith only [hx.2, hy.2, mul_le_mul_of_nonneg_left sub ha]⟩

private theorem tie (hx : Weight i x a) (hy : Weight j y b)
    (eq : x = y) (ha : a < 32) (hb : b < 32) : i = j := by
  rcases lt_trichotomy i j with lt | same | gt
  · linarith only [gap lt, eq, hx.1, hy.2, mul_lt_mul_of_pos_right hb (pos j)]
  · exact same
  · linarith only [gap gt, eq, hy.1, hx.2, mul_lt_mul_of_pos_right ha (pos i)]

end Weight

private theorem twin (hi : 0 < i) : Funded (1+X i) :=
  ⟨by linarith only [pos i], by linarith only [narrow hi]⟩

private theorem triple (hi : 0 < i) (hj : 0 < j) : Funded (1+X i+X j) :=
  ⟨by linarith only [pos i, pos j], by linarith only [narrow hi, narrow hj]⟩

private theorem address (near : Near n x) (sep : n ≠ j) (order : j < m)
    (eq : x + X i = X j + X m) : j = i ∧ x = X m := by
  have cut := Weight.tie (Weight.add (show Weight n x 2 from near) (unit i))
    ((unit j).add (unit m)) eq (by norm_num) (by norm_num)
  have same : j = i := by omega
  exact ⟨same, by linarith only [eq, congrArg X same]⟩

/-- The four-row schedule. Here u exceeds the proposed input exponent
by the stride h, and b is the gap between the last two stamps. -/
theorem three {u v w b h : ℕ} {p r : ℚ}
    (near : Near n x) (fp : Funded p) (fr : Funded r)
    (hb : 0 < b) (hj : j < m) (endStamp : m+h = u)
    (sn : Slot 3 n) (sj : Slot 1 j) (su : Slot 2 u) (sv : Slot 1 v) (sw : Slot 2 w)
    (first : r = (1 + X j + X m + X u - x)*p)
    (second : r = 1 + X b + X u*p)
    (third : X v*r = X b + X w*(1+X b)) :
    v = b ∧ w = 2*b ∧ u = 2*b ∧ j = b ∧ n+h = 2*b ∧ x = X m := by
  have start := Weight.tie (load v fr) ((unit b).add (load w (twin hb))) third
    (by norm_num) (by norm_num)
  have vb : v = b := by omega
  have bill : X (u+b)*p + X (b+b) = X w*(1+X b) := by
    have h : X b*(1+X b+X u*p) = X b+X w*(1+X b) := by
      simpa only [vb, second] using third
    rw [plus, plus]
    linear_combination h
  have tag := Weight.tie ((load _ fp).add (unit _)) (load _ (twin hb)) bill
    (by norm_num) (by norm_num)
  have wb : w = b+b := by omega
  have paid : X (u+b)*p = X (w+b) := by
    have h : X (u+b)*p + X w = X w*(1+X b) := by rw [← bill, wb]
    rw [plus w]
    linear_combination h
  obtain ⟨equal, one⟩ := collapse paid fp
  have ub : u = 2*b := by omega
  have final : x + X b = X j + X m := by
    have e := first.symm.trans second
    simpa only [one, mul_one] using (show x*p + X b = X j*p + X m*p by linear_combination -e + one)
  have sep : n ≠ j := by omega
  obtain ⟨jb, hit⟩ := address near sep hj final
  have mn := Weight.tie (show Weight n x 2 from near) (unit m) hit
    (by norm_num) (by norm_num)
  exact ⟨vb, by omega, ub, jb, by omega, hit⟩

/-- Reading the penultimate row forces the two gaps a and b between
the last three stamps. Equations use the normalized final denominator. -/
private theorem back {a b w i t : ℕ} {p r : ℚ}
    (fr : Funded r) (ha : 0 < a) (ab : a < b) (it : i < t)
    (sa : Slot 1 a) (sb : Slot 2 b) (sw : Slot 3 w) (si : Slot 3 i) (st : Slot 6 t)
    (bill : p = 1 + X a + X b + X w*r)
    (cost : X a*p = X a + X b + (X i + X t)*(1+X a+X b)) :
    b = a+a ∧ i = a+b ∧ w = i ∧
    X (a+w) * (r - (1+X a)) = X t*(1+X a+X b) := by
  have f := triple ha (ha.trans ab)
  have cut : X (a+a)*(1+X (b-a)) + X (a+w)*r =
      X b + (X i*(1+X a+X b) + X t*(1+X a+X b)) := by
    have fold : X (a+a)*X (b-a) = X a*X b := by
      rw [← plus, show a+a+(b-a) = a+b by omega, plus]
    have collect : X (a+a)*(1+X (b-a)) = X a*X a+X a*X b := by
      rw [mul_add, mul_one, fold, plus]
    rw [collect, plus]
    linear_combination cost - X a * bill
  have first := Weight.tie
    ((load _ (twin (show 0 < b-a by omega))).add (load _ fr))
    ((unit _).add ((load _ f).add (load _ f))) cut (by norm_num) (by norm_num)
  have ba : b = a+a := by omega
  have cancel : X (a+w)*r + X (a+b) =
      X i*(1+X a+X b) + X t*(1+X a+X b) := by
    have fold : X b = X a*X a := by rw [ba, plus]
    rw [plus, plus]
    linear_combination cost - X a * bill + fold
  have second := Weight.tie ((load _ fr).add (unit _))
    ((load _ f).add (load _ f)) cancel (by norm_num) (by norm_num)
  have ia : i = a+b := by omega
  have collect : X (a+w)*r = X (i+a)*(1+X a) + X t*(1+X a+X b) := by
    have eq : X (a+w)*r + X i = X i*(1+X a+X b) + X t*(1+X a+X b) := by
      simpa only [ia] using cancel
    rw [plus i a]
    have fold : X b = X a*X a := by rw [ba, plus]
    linear_combination eq + X i * fold
  have third := Weight.tie (load _ fr) ((load _ (twin ha)).add (load _ f))
    collect (by norm_num) (by norm_num)
  have wi : w = i := by omega
  refine ⟨ba, ia, wi, ?_⟩
  rw [mul_sub, collect, show a+w = i+a by omega]
  ring

/-- The six-row schedule. The fifth and sixth rows are expressed after
the leading terms in each are matched. -/
theorem eight {a b i k l t u v w : ℕ} {p r s d : ℚ}
    (near : Near n x) (fp : Funded p) (fr : Funded r) (fs : Funded s) (fd : Funded d)
    (ha : 0 < a) (ab : a < b) (ju : j < u) (it : i < t)
    (sn : Slot 3 n) (sj : Slot 1 j) (sl : Slot 2 l) (su : Slot 3 u)
    (sv : Slot 3 v) (sw : Slot 3 w) (sa : Slot 1 a) (sb : Slot 2 b)
    (si : Slot 3 i) (st : Slot 6 t) (sk : Slot 1 k)
    (first : r = (1 + X j + X u - x)*p)
    (second : s = (1 + X l + X v)*r - X u*p)
    (third : d = (1 + X w)*s - X v*r)
    (fourth : d = 1 + X a + X b + X w*s)
    (fifth : X k*d = X a + X b + (X i + X t)*(1+X a+X b)) :
    k = a ∧ b = 2*a ∧ i = 3*a ∧ w = 3*a ∧ t = 6*a ∧ v = 3*a ∧
      l = 2*a ∧ u = 3*a ∧ j = a ∧ n = 3*a ∧ x = X u := by
  have f := triple ha (ha.trans ab)
  have eq : X k*d = (X a+X b) + (X i*(1+X a+X b)+X t*(1+X a+X b)) := by
    rw [fifth, add_mul]
  have lead := Weight.tie (load k fd)
    (((unit a).add (unit b)).add ((load i f).add (load t f))) eq (by norm_num) (by norm_num)
  have ka : k = a := by omega
  have cost₀ : X a*d = X a+X b+(X i+X t)*(1+X a+X b) := by simpa only [ka] using fifth
  obtain ⟨ba, ia, wi, bill⟩ := back fs ha ab it sa sb sw si st fourth cost₀
  have carry : s = 1 + X a + X b + X v*r := by linear_combination fourth - third
  have cost : X (a+w+b) + X (a+w+v)*r = X t*(1+X a+X b) := by
    rw [plus (a+w), plus (a+w)]
    linear_combination bill - X (a+w) * carry
  have tag := Weight.tie ((unit _).add (load _ fr)) (load _ (triple ha (ha.trans ab)))
    cost (by norm_num) (by norm_num)
  have ta : t = a+w+b := by omega
  have paid : X v*r = X (a+b)*(1+X a) := by
    refine mul_left_cancel₀ (pos (a+w)).ne' ?_
    have eq : X (a+w+b) + X (a+w+v)*r = X (a+w+b)*(1+X a+X b) := by
      simpa only [ta] using cost
    have fold : X b = X a*X a := by rw [ba, plus]
    have tie : X (a+w)*X b + X (a+w)*X v*r =
        X (a+w)*X b*(1+X a+X b) := by
      simpa only [plus (a+w)] using eq
    rw [plus a b]
    linear_combination tie + X (a+w)*X b * fold
  have eqv := Weight.tie (load _ fr) (load _ (twin ha)) paid (by norm_num) (by norm_num)
  have rvalue := mul_left_cancel₀ (pos v).ne'
    (show X v * r = X v * (1+X a) by simpa only [eqv] using paid)
  have cost₁ : X u*p + X b = X l*(1+X a) := by
    have eq : 1+X a+X b+X v*r = (1+X l+X v)*r-X u*p := carry.symm.trans second
    linear_combination eq + (X l + 1) * rvalue
  have tag₁ := Weight.tie ((load _ fp).add (unit _)) (load _ (twin ha)) cost₁
    (by norm_num) (by norm_num)
  have la : l = b := by omega
  have paid₁ : X u*p = X (b+a) := by
    have eq : X u*p + X b = X b*(1+X a) := by simpa only [la] using cost₁
    rw [plus]
    linear_combination eq
  obtain ⟨ua, one⟩ := collapse paid₁ fp
  have final : x + X a = X j + X u := by
    have eq := first.symm.trans rvalue
    have h : 1 + X j + X u - x = 1 + X a := by simpa only [one, mul_one] using eq
    linarith only [h]
  obtain ⟨ja, hit⟩ := address near (show n ≠ j by omega) ju final
  have nu := Weight.tie (show Weight n x 2 from near) (unit u) hit (by norm_num) (by norm_num)
  exact ⟨ka, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    ja, by omega, hit⟩

/-- Ticks in order of action. A true tick also adds to the denominator. -/
def ticks : List Bool → ℚ × ℚ → ℚ × ℚ
  | [], p => p
  | b :: bs, (r, s) =>
      ticks bs (r/64, s + if b then r/4096 else 0)

/-- Total ink from a sequence of ticks starting after position i. -/
def ink : ℕ → List Bool → ℚ
  | _, [] => 0
  | i, b :: bs => (if b then X (i+2) else 0) + ink (i+1) bs

private theorem advance (bs : List Bool) (i : ℕ) (p s : ℚ) :
    ticks bs (X i*p, s) = (X (i+bs.length)*p, s + ink i bs*p) := by
  induction bs generalizing i s with
  | nil => simp [ticks, ink]
  | cons b bs ih =>
    have step : X i*p/64 = X (i+1)*p := by rw [plus]; norm_num [X]; ring
    rw [ticks, step, ih, List.length_cons, show i+(bs.length+1) = i+1+bs.length by omega, ink]
    have next : X (i+2) = X i/4096 := by rw [plus]; norm_num [X]; ring
    cases b
    · simp
    · simp only [if_true, next, Prod.mk.injEq, true_and]
      ring

/-- A reciprocal followed by any string of ticks, on a homogeneous column. -/
theorem row (bs : List Bool) (r s : ℚ) :
    ticks bs (s/64, s-r) =
      (X (bs.length+1)*s, (1 + ink 1 bs)*s-r) := by
  have step : s/64 = X 1*s := by norm_num [X]; ring
  rw [step, advance, Nat.add_comm 1]
  exact Prod.ext rfl (by dsimp; ring)

/-- The upper shear run of length n. -/
def upper (n : ℕ) (p : ℚ × ℚ) : ℚ × ℚ := (p.1 + n*p.2, p.2)

/-- The lower shear run of length n. -/
def lower (n : ℕ) (p : ℚ × ℚ) : ℚ × ℚ := (p.1, n*p.1/480 + p.2)

/-- Send the interval between −4/7 and 1/2 to the positive cone. -/
def chart (r s : ℚ) : ℚ × ℚ := (21*r + 12*s, s/2-r)

/-- Two shears supply ticks of ratio 1/4. The reciprocal consumes
two ticks. All three column identities use determinant-one lifts. -/
theorem shears (r s : ℚ) :
    upper 9 (lower 16 (upper 6 (chart r s))) = chart (r/2) (2*s) ∧
    lower 5 (upper 16 (lower 10 (chart r s))) = chart (r/2) (2*s+r/8) ∧
    upper 9 (lower 16 (upper 51 (chart r s))) = chart (s/4) (4*(s-r)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [upper, lower, chart, Prod.mk.injEq]
    exact ⟨by ring, by ring⟩
  · simp only [upper, lower, chart, Prod.mk.injEq]
    exact ⟨by ring, by ring⟩
  · simp only [upper, lower, chart, Prod.mk.injEq]
    exact ⟨by ring, by ring⟩

/-- A delimiter and two data symbols with exactly the same action:
each advances the clock by two ticks. -/
theorem spellings (r s : ℚ) :
    upper 13 (lower 30 (upper 16 (lower 5 (chart r s)))) = chart (r/4) (4*s) ∧
    upper 11 (lower 24 (upper 20 (lower 8 (chart r s)))) = chart (r/4) (4*s) ∧
    upper 9 (lower 20 (upper 24 (lower 10 (chart r s)))) = chart (r/4) (4*s) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [upper, lower, chart, Prod.mk.injEq]
    exact ⟨by ring, by ring⟩
  · simp only [upper, lower, chart, Prod.mk.injEq]
    exact ⟨by ring, by ring⟩
  · simp only [upper, lower, chart, Prod.mk.injEq]
    exact ⟨by ring, by ring⟩

end MatrixMortality.ClockVolley
