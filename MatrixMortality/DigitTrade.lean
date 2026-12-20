import MatrixMortality.DigitAlarm

/-!
# Two independent counts from a single real interval test

The alarm fixes the sum of two exponents. A difference of even one
in either exponent would throw the second pulse point out of range.
The third digit then writes the new register.
-/

namespace MatrixMortality.Digit

variable {α β C u d V θ B E J z : ℚ} {i j k l m n p r : ℕ}

/-- Ratio of the slope actually traversed to the prescribed slope. -/
def drift (α β : ℚ) (i j k l : ℕ) := α^i*β^j/(α^k*β^l)

private theorem far (ha : 0 < α) (hab : α < β) (budget : i+j = k+l) (excess : l < j) :
    β/α ≤ drift α β i j k l := by
  have hb := ha.trans hab
  have big := (one_lt_div ha).mpr hab
  have decomp (a b : ℕ) : α^a*β^b = α^(a+b)*(β/α)^b := by
    rw [pow_add,div_pow]
    field_simp
  rw [drift,decomp i j,decomp k l,budget,mul_div_mul_left _ _ (by positivity)]
  exact (le_div_iff₀ (by positivity)).mpr
    (by rw [← pow_succ']; exact pow_le_pow_right₀ big.le excess)

private theorem near (ha : 0 < α) (hab : α < β) (budget : i+j = k+l) (deficit : j < l) :
    drift α β i j k l ≤ α/β := by
  have hb := ha.trans hab
  have low := far ha hab budget.symm deficit
  rw [drift,div_le_div_iff₀ (by positivity) hb,mul_comm _ β,mul_comm α]
  exact (div_le_div_iff₀ ha (by positivity)).mp low

/-- The adjustable digit between two fixed reciprocal digits. -/
def middle (C u d H : ℚ) := u^2/C*H-u-d

/-- The point exposed between the second and third digits. -/
def exposed (C u d H V : ℚ) :=
  peel C (middle C u d H) (peel C (C/u) (chart C u V))

theorem expose (hc : 0 < C) (hu : 0 < u) (hv : V ≠ 0) (hx : chart C u V ≠ 0) (H : ℚ) :
    exposed C u d H V = d+u^2/C*(V-H) := by
  have yn : peel C (C/u) (chart C u V) ≠ 0 := by
    intro h
    have eq := sub_eq_zero.mp h
    have hit := mul_left_cancel₀ hc.ne' ((div_eq_div_iff hx hu.ne').mp eq)
    have zero : C/V = 0 := by
      have same : u = u-C/V := hit
      linarith
    exact div_ne_zero hc.ne' hv zero
  unfold exposed peel middle
  change C/peel C (C/u) (chart C u V)-(u^2/C*H-u-d) = _
  field_simp
  unfold peel
  field_simp
  unfold chart
  field_simp
  ring

/-- A correct pulse exchanges additive error for a new large coefficient. -/
theorem fire (hc : 0 < C) (hu : 0 < u) (hd : 0 < d) (he : 0 < E)
    (hv : V ≠ 0) (hx : chart C u V ≠ 0) {H : ℚ} (hit : V = H+E) (z : ℚ) :
    peel C (C/d-z) (exposed C u d H V) = chart C z (d+C*d^2/u^2/E) := by
  rw [expose hc hu hv hx,hit,add_sub_cancel_left,peel,chart]
  field_simp
  ring

/-- Quantitative separation needed by the real test, uniform in the exponents. -/
structure Window (α β C u d B E J : ℚ) : Prop where
  slow : 0 < α
  split : α < β
  fuel : 0 < C
  pulse : 0 < u
  center : 0 < d
  coeff : 0 < B
  error : 0 < E
  fits : d+u^2/C*E ≤ J
  wide : J < u^2/C*B*(1-α/β)

theorem Window.balance (w : Window α β C u d B E J)
    (budget : i+j = k+l) (total : V = θ+E+B*drift α β i j k l)
    (hv : V ≠ 0) (hx : chart C u V ≠ 0) :
    0 < exposed C u d (θ+B) V ∧ exposed C u d (θ+B) V ≤ J ↔ i = k ∧ j = l := by
  have hw := w.wide
  have fit := w.fits
  have amp : 0 < u^2/C*B := mul_pos (div_pos (pow_pos w.pulse _) w.fuel) w.coeff
  have base : 0 < d+u^2/C*E :=
    add_pos w.center (mul_pos (div_pos (pow_pos w.pulse _) w.fuel) w.error)
  rw [expose w.fuel w.pulse hv hx,total]
  constructor
  · rintro ⟨lo,hi⟩
    rcases lt_trichotomy j l with lt | eq | gt
    · have short := mul_le_mul_of_nonneg_left (near w.slow w.split budget lt) amp.le
      linarith
    · exact ⟨by omega,eq⟩
    · have bound : 1-α/β ≤ β/α-1 := by
        have ha := w.slow
        have hb := w.slow.trans w.split
        field_simp
        nlinarith [sq_nonneg (α-β)]
      have extra := mul_le_mul_of_nonneg_left (far w.slow w.split budget gt) amp.le
      have room := mul_le_mul_of_nonneg_left bound amp.le
      linarith
  · rintro ⟨rfl,rfl⟩
    have ha := w.slow
    have hb := w.slow.trans w.split
    rw [drift,div_self (by positivity),mul_one,show θ+E+B-(θ+B) = E by ring]
    exact ⟨base,fit⟩

/-- All observations made before the last digit. -/
def Pass (α β C u d θ B E J : ℚ) (i j k l : ℕ) : Prop :=
  let V := θ+E+B*drift α β i j k l
  i+j = k+l ∧ 0 < exposed C u d (θ+B) V ∧ exposed C u d (θ+B) V ≤ J

theorem Window.pass_iff (w : Window α β C u d B E J)
    (total : V = θ+E+B*drift α β i j k l)
    (hv : V ≠ 0) (hx : chart C u V ≠ 0) :
    Pass α β C u d θ B E J i j k l ↔ i = k ∧ j = l := by
  unfold Pass
  dsimp only
  rw [← total]
  constructor
  · exact fun h => (w.balance h.1 total hv hx).mp h.2
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,(w.balance rfl total hv hx).mpr ⟨rfl,rfl⟩⟩

/-- Passing the two tests forces the exact register. -/
theorem Window.force (w : Window α β C u d B E J)
    (total : V = θ+E+B*drift α β i j k l)
    (hv : V ≠ 0) (hx : chart C u V ≠ 0)
    (accepted : Pass α β C u d θ B E J i j k l) (z : ℚ) :
    peel C (C/d-z) (exposed C u d (θ+B) V) = chart C z (d+C*d^2/u^2/E) := by
  obtain ⟨rfl,rfl⟩ := (w.pass_iff total hv hx).mp accepted
  have ha := w.slow
  have hb := w.slow.trans w.split
  have hit : V = θ+B+E := by
    rw [total,drift,div_self (by positivity),mul_one]
    ring
  exact fire w.fuel w.pulse w.center w.error hv hx hit z

/-- First half of a trade of type p+1. -/
theorem Window.withdraw (w : Window α β C u d B E J)
    (total : V = θ+E+B*drift α β (r+1+p*m) ((p+1)*m) n n)
    (hv : V ≠ 0) (hx : chart C u V ≠ 0) :
    Pass α β C u d θ B E J (r+1+p*m) ((p+1)*m) n n ↔ n = (p+1)*m ∧ r+1 = m := by
  rw [w.pass_iff total hv hx,Nat.succ_mul]
  omega

/-- Second half of a trade of type p+1. -/
theorem Window.deposit (w : Window α β C u d B E J)
    (total : V = θ+E+B*drift α β m (r+1+m) (p*n) ((p+1)*n))
    (hv : V ≠ 0) (hx : chart C u V ≠ 0) :
    Pass α β C u d θ B E J m (r+1+m) (p*n) ((p+1)*n) ↔ m = p*n ∧ n = r+1 := by
  rw [w.pass_iff total hv hx,Nat.succ_mul]
  omega

end MatrixMortality.Digit
