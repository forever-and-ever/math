import MatrixMortality.RationalBlockMatch

/-!
# The radix for a five-state binary pair

A positive wait counts one block digit. Besides protecting the digits we need the
divisibility 2q+1 ∣ qu−1 to realize a particular affine contraction. Choosing the
modulus before choosing the base does both jobs.
-/

namespace MatrixMortality.FiveState

/-- The universal compiler emits even widths at least ten. -/
structure Radix where
  /-- One less than the deletion width. -/
  b : ℕ
  /-- Numerator of the letter weight. -/
  p : ℕ
  /-- Denominator of the letter weight. -/
  q : ℕ
  /-- Adjacent integers give both coprimality and the steering congruence. -/
  next : p + 1 = q
  /-- Even numerator lets the first symbol control parity. -/
  even : Even p
  /-- Width parity. -/
  odd : Odd b
  /-- No single canonical digit can start a carry. -/
  room : 4 * (b + 5) < q
  /-- Calibration of the slope available at one b-return. -/
  tune : 2 * q + 1 + 2 ^ (b+1) = 3 ^ b

namespace Radix

private theorem ample (b : ℕ) (large : 9 ≤ b) :
    2 * (4 * (b + 5) + 1) + 1 + 2 ^ (b+1) ≤ 3 ^ b := by
  induction b, large using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    rw [pow_succ 3, pow_succ 2 (n+1)]
    omega

/-- Fix the arithmetic once, independently of the input body. -/
theorem exists_of_width (b : ℕ) (large : 9 ≤ b) (odd : Odd b) :
    ∃ c : Radix, c.b = b := by
  have bound := ample b large
  have pow3 : 3 ^ b % 4 = 3 := by
    obtain ⟨k, hk⟩ := odd
    have nine : 9 ≡ 1 [MOD 4] := by decide
    rw [hk, pow_succ, pow_mul]
    have congr := (nine.pow k).mul_right 3
    simpa only [one_pow, one_mul, show (3:ℕ)^2 = 9 by decide,
      show (3:ℕ)%4=3 by decide] using (show 9 ^ k * 3 % 4 = 1 ^ k * 3 % 4 from congr)
  have pow2 : 4 ∣ 2 ^ (b + 1) := pow_dvd_pow 2 (by omega : 2 ≤ b + 1)
  have rem := Nat.mod_eq_zero_of_dvd pow2
  let q := (3 ^ b - 2 ^ (b+1) - 1)/2
  refine ⟨⟨b, q-1, q, ?_, Nat.even_iff.mpr ?_, odd, ?_, ?_⟩, rfl⟩
  · dsimp [q]; omega
  · dsimp [q]; omega
  · dsimp [q]; omega
  · dsimp [q]; omega

variable (c : Radix)

/-- Denominator clearing the positions inside a block. -/
def s := c.q ^ c.b
/-- Numerator of the last place in a block. -/
def u := c.p ^ c.b
/-- Denominator in the terminal marker. -/
def D := c.s - c.u
/-- Integral numerator of the block stride. -/
def P := c.p ^ (c.b + 1)
/-- Integral denominator of the block stride. -/
def Q := c.q ^ (c.b + 1)
/-- Ratio between the two homotheties. -/
def m := 2 * c.q + 1
/-- Even shift making every canonical wait positive. -/
def B := c.p * ((c.s + c.u + 1) / c.q)
/-- Place ratio of adjacent letters. -/
def r : ℚ := c.p / (c.q : ℚ)
/-- Place ratio of successive blocks. -/
def R : ℚ := c.r ^ (c.b + 1)
/-- Ratio of a block to one letter. -/
def ratio : ℚ := c.u / (c.s : ℚ)

theorem b_pos : 0 < c.b := by obtain ⟨k,h⟩ := c.odd; omega

theorem p_pos : 1 < c.p := by have := c.room; have := c.next; omega

theorem q_pos : 1 < c.q := by have := c.room; omega

theorem p_lt : c.p < c.q := by have := c.next; omega

theorem q_odd : Odd c.q := by rw [← c.next]; exact c.even.add_one

theorem s_pos : 0 < c.s := pow_pos (by have := c.q_pos; omega) _

theorem u_pos : 0 < c.u := pow_pos (by have := c.p_pos; omega) _

theorem u_lt : c.u < c.s := Nat.pow_lt_pow_left c.p_lt c.b_pos.ne'

theorem D_pos : 0 < c.D := Nat.sub_pos_of_lt c.u_lt

theorem P_pos : 0 < c.P := pow_pos (by have := c.p_pos; omega) _

theorem Q_gt : 1 < c.Q := one_lt_pow₀ c.q_pos (Nat.succ_ne_zero _)

theorem P_lt : c.P < c.Q := Nat.pow_lt_pow_left c.p_lt (Nat.succ_ne_zero _)

theorem coprime : Nat.Coprime c.p c.q := by rw [← c.next]; simp

theorem powers_coprime : Nat.Coprime c.P c.Q :=
  (c.coprime.pow_left _).pow_right _

theorem s_odd : Odd c.s := c.q_odd.pow

theorem u_even : Even c.u := c.even.pow_of_ne_zero c.b_pos.ne'

theorem B_even : Even c.B := c.even.mul_right _

theorem B_eq : c.B * c.q = c.p * (c.s + c.u + 1) := by
  have last : c.q ∣ c.u + 1 := by
    have h := c.odd.add_dvd_pow_add_pow (c.p : ℤ) 1
    rw [one_pow] at h
    rw [← c.next, u]
    exact_mod_cast h
  have divides : c.q ∣ c.s + c.u + 1 := by
    rw [add_assoc]
    exact dvd_add (dvd_pow_self _ c.b_pos.ne') last
  rw [B, mul_assoc, Nat.div_mul_cancel divides]

theorem B_pos : 0 < c.B := by
  have hp := c.p_pos
  have pos : 0 < c.B * c.q := by rw [c.B_eq]; exact Nat.mul_pos (by omega) (by omega)
  exact Nat.pos_of_mul_pos_right pos

private theorem bernoulli (n : ℕ) : c.q ^ (n+1) ≤ c.p ^ (n+1) + (n+1)*c.q ^ n := by
  induction n with
  | zero => simp [c.next]
  | succ n ih =>
    calc
      c.q ^ (n+1+1) = (c.p+1) * c.q ^ (n+1) := by rw [c.next, pow_succ']
      _ = c.p * c.q ^ (n+1) + c.q ^ (n+1) := by ring
      _ ≤ c.p * (c.p ^ (n+1) + (n+1)*c.q ^ n) + c.q ^ (n+1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ ih) _
      _ ≤ c.p ^ (n+1+1) + (n+1+1)*c.q ^ (n+1) := by
        have h := Nat.mul_le_mul_right ((n+1)*c.q ^ n) c.p_lt.le
        rw [pow_succ' c.p (n+1), pow_succ' c.q n]
        nlinarith

theorem digit_bound : c.B + c.s + (c.b+1)*c.s < c.P := by
  have fee : c.B ≤ 3*c.s := by
    refine Nat.le_of_mul_le_mul_right ?_ (show 0 < c.q by have := c.q_pos; omega)
    rw [c.B_eq, mul_comm (3*c.s)]
    exact Nat.mul_le_mul c.p_lt.le (by have := c.u_lt; omega)
  have h : c.q*c.s ≤ c.P + (c.b+1)*c.s := by
    simpa only [s, P, pow_succ' c.q c.b] using c.bernoulli c.b
  have reserve := Nat.mul_lt_mul_of_pos_right c.room c.s_pos
  nlinarith

theorem r_pos : 0 < c.r := div_pos (by exact_mod_cast (Nat.zero_lt_of_lt c.p_pos))
  (by exact_mod_cast (Nat.zero_lt_of_lt c.q_pos))

theorem R_pos : 0 < c.R := pow_pos c.r_pos _

theorem r_lt : c.r < 1 :=
  (div_lt_one (by exact_mod_cast (Nat.zero_lt_of_lt c.q_pos) : (0 : ℚ) < c.q)).mpr
    (by exact_mod_cast c.p_lt)

theorem R_eq : c.R = c.P / (c.Q : ℚ) := by simp [R, r, P, Q, div_pow]

theorem R_ratio : c.R = c.r * c.ratio := by
  simp only [R, pow_succ', ratio, u, s, r, div_pow, Nat.cast_pow]

theorem D_cast : (c.D : ℚ) = c.s - (c.u : ℚ) := Nat.cast_sub c.u_lt.le

theorem B_cast : (c.B : ℚ) = c.r * (c.s + c.u + 1 : ℚ) := by
  have eqn : (c.B : ℚ) * c.q = c.p * (c.s + c.u + 1 : ℚ) := by exact_mod_cast c.B_eq
  have qpos : (0 : ℚ) < c.q := by exact_mod_cast Nat.zero_lt_of_lt c.q_pos
  unfold r
  field_simp
  linarith

theorem calibration : c.m ∣ c.q * c.u - 1 := by
  have left : (2 * c.q : ℤ) ≡ -1 [ZMOD (c.m : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-1, by simp only [m, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring⟩
  have right : (2 * c.p : ℤ) ≡ -3 [ZMOD (c.m : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-1, by
      simp only [m, ← c.next, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      ring⟩
  have congruence : 2 ^ (c.b+1) * (c.q * c.u) ≡ 2 ^ (c.b+1) * 1 [MOD c.m] := by
    rw [Nat.modEq_iff_dvd]
    push_cast
    have tuned : (2 : ℤ) ^ (c.b+1) + c.m = 3 ^ c.b := by
      rw [add_comm]
      exact_mod_cast c.tune
    have step := left.mul (right.pow c.b)
    rw [c.odd.neg_pow, neg_mul_neg, one_mul] at step
    rw [show (2 : ℤ) ^ (c.b+1) * (c.q * (c.u : ℤ)) =
        2 * c.q * (2 * (c.p : ℤ)) ^ c.b by simp only [u, Nat.cast_pow, mul_pow, pow_succ]; ring]
    rw [mul_one]
    have h := dvd_sub step.dvd (dvd_refl (c.m : ℤ))
    rw [← tuned, add_sub_right_comm, add_sub_cancel_right] at h
    exact h
  have odd : Odd c.m := ⟨c.q, rfl⟩
  have cancel := Nat.ModEq.cancel_left_of_coprime
    ((Nat.coprime_two_left.mpr odd).symm.pow_right (c.b+1)) congruence
  have le := Nat.mul_pos (Nat.zero_lt_of_lt c.q_pos) c.u_pos
  exact (Nat.modEq_iff_dvd' le).mp cancel.symm

end Radix
end MatrixMortality.FiveState
