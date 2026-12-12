import MatrixMortality.FiveState.Even

/-!
# Two reciprocal slopes give a translation

The one-b loop supplies a contraction of ratio 1/m. A sufficiently high
power of it makes the two-b trace-zero bid large enough to be represented
by two even digits. We extract the expansion of ratio m about a different
center. Their product subtracts exactly 2r from the affine coordinate.
-/

namespace MatrixMortality.FiveState

open scoped Matrix

/-- Horizontal translation in the affine chart. -/
def shift (t : ℚ) : Plane := !![1, t; 0, 1]

theorem shift_pow (t : ℚ) (n : ℕ) : shift t ^ n = shift (n*t) := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [shift]
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [shift, Matrix.mul_apply, Fin.sum_univ_succ]
    ring

namespace Radix

variable (c : Radix)

theorem ratio_pos : 0 < c.ratio := div_pos (by exact_mod_cast c.u_pos) c.sQ

theorem m_gt : (1 : ℚ) < c.m := by
  have h : 1 < c.m := by unfold m; have := c.q_pos; omega
  exact_mod_cast h

private theorem one_level : c.level c.r c.ratio = c.s - c.r := by
  have := c.sQ
  have d := c.dQ
  rw [level, ratio, D_cast]
  have pos : 0 < (c.s : ℚ) - c.u := by rw [← c.D_cast]; exact d
  field_simp

private theorem one_pivot : c.pivot c.ratio = c.s + (c.u : ℚ) - 1 := by
  have := c.sQ
  have pos := sub_pos.mpr (show (c.u : ℚ) < c.s by exact_mod_cast c.u_lt)
  rw [pivot, ratio, D_cast]
  field_simp

private theorem one_bids :
    ∃ i j : ℕ, Even i ∧ Even j ∧ (i : ℚ) = c.pivot c.ratio ∧
      (j : ℚ) = c.level c.r c.ratio + (c.m : ℚ)⁻¹ * (c.pivot c.ratio - c.level c.r c.ratio) := by
  obtain ⟨k, hk⟩ := c.calibration
  have hq := c.q_pos
  have hu := c.u_pos
  have one := Nat.mul_pos (Nat.zero_lt_of_lt hq) hu
  have split : c.q*c.u = c.m*k + 1 := by omega
  have small : 2*k ≤ c.u := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.zero_lt_of_lt hq)
    rw [split, m]
    nlinarith
  have hs := c.s_pos
  have odd := Nat.odd_iff.mp c.s_odd
  have even := Nat.even_iff.mp c.u_even
  refine ⟨c.s+c.u-1, c.s+c.u-1-2*k, Nat.even_iff.mpr (by omega),
    Nat.even_iff.mpr (by omega), ?_, ?_⟩
  · rw [one_pivot, Nat.cast_sub (by omega)]
    push_cast
    rfl
  · rw [one_pivot, one_level, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    have pos := c.qQ
    have div : (c.q : ℚ)*c.u = c.m*(k : ℚ) + 1 := by exact_mod_cast split
    have succ : (c.q : ℚ) = c.p+1 := by exact_mod_cast c.next.symm
    push_cast
    have mm : (c.m : ℚ) = 2*c.q + 1 := by simp [m]
    have hm : (0 : ℚ) < c.m := by linarith [c.m_gt]
    have qr : (c.q : ℚ)*c.r = c.p := by unfold r; field_simp
    rw [inv_mul_eq_div, ← sub_eq_iff_eq_add', eq_div_iff hm.ne']
    rw [mm] at div ⊢
    linear_combination 2 * div + 2 * qr - 2 * succ

theorem contraction (body : List TagLetter) :
    Plays (c.moves body) (dilate c.r (c.m : ℚ)⁻¹) := by
  obtain ⟨i, j, ei, ej, hi, hj⟩ := c.one_bids
  have base := c.play_one body ei
  have changed := c.play_one body ej
  rw [hi] at base
  rw [hj] at changed
  have unit : Plays (c.moves body) 1 := ⟨[], 1, one_ne_zero, by simp⟩
  refine c.harvest base changed unit ?_ c.ratio_pos ?_ (by simp)
  · have := c.sQ
    simp [blank, pivot]
    field_simp
    ring
  · rw [one_level, one_pivot]
    have hu : (1 : ℚ) ≤ c.u := by exact_mod_cast c.u_pos
    linarith [c.r_pos]

/-- Slope of the two-b bid as a function of the reciprocal contraction. -/
private def rise : ℚ :=
  c.s * (c.ratio^2 - (1-c.r)*(1-c.ratio^2)/c.D)

private theorem rise_eq : c.Q * c.rise = (c.q : ℚ)*c.u^2 - c.s - c.u := by
  have := c.sQ
  have q := c.qQ
  have pos := sub_pos.mpr (show (c.u : ℚ) < c.s by exact_mod_cast c.u_lt)
  have succ : (c.p : ℚ) = c.q - 1 := by
    have h : (c.q : ℚ) = c.p + 1 := by exact_mod_cast c.next.symm
    linarith
  have qeq : (c.Q : ℚ) = c.s * (c.q : ℚ) := by simp [Q, s, pow_succ]
  rw [qeq, rise, ratio, D_cast, r, succ]
  field_simp
  ring

private theorem rise_pos : 0 < c.rise := by
  have sq : c.s ≤ c.u^2 := by
    have h : c.q ≤ c.p^2 := by
      rw [← c.next]
      nlinarith [c.p_pos]
    simpa only [s, u, ← pow_mul, Nat.mul_comm 2] using Nat.pow_le_pow_left h c.b
  have q : 2 ≤ (c.q : ℚ) := by exact_mod_cast c.q_pos
  have sqQ : (c.s : ℚ) ≤ c.u^2 := by exact_mod_cast sq
  have positive : 0 < c.Q * c.rise := by
    rw [rise_eq]
    have less : (c.u : ℚ) < c.s := by exact_mod_cast c.u_lt
    nlinarith [mul_le_mul_of_nonneg_right q (sq_nonneg (c.u : ℚ))]
  exact pos_of_mul_pos_right positive (Nat.cast_nonneg _)

private theorem two_even : ∃ a : ℤ, c.Q * c.pivot (c.ratio^2) = 2 * (a : ℚ) := by
  have eqn : c.Q * c.pivot (c.ratio^2) =
      c.q * ((c.s : ℚ)^2 + c.u^2 - c.s - c.u) := by
    have := c.sQ
    have pos := sub_pos.mpr (show (c.u : ℚ) < c.s by exact_mod_cast c.u_lt)
    have qeq : (c.Q : ℚ) = c.s * (c.q : ℚ) := by simp [Q, s, pow_succ]
    rw [qeq, pivot, ratio, D_cast]
    field_simp
    ring
  have twice (n : ℤ) : Even (n^2 - n) := by
    rw [sq, ← sub_one_mul]
    rcases Int.even_or_odd n with even | ⟨k, odd⟩
    · exact even.mul_left _
    · exact (show Even (n-1) from ⟨k, by omega⟩).mul_right _
  obtain ⟨a, ha⟩ := twice c.s
  obtain ⟨b, hb⟩ := twice c.u
  refine ⟨c.q * (a+b), ?_⟩
  rw [eqn]
  have ea : (c.s : ℚ)^2 - c.s = (a : ℚ) + a := by exact_mod_cast ha
  have eb : (c.u : ℚ)^2 - c.u = (b : ℚ) + b := by exact_mod_cast hb
  push_cast
  linear_combination (c.q : ℚ) * (ea + eb)

private theorem two_correction :
    ∃ a : ℤ, ((c.m : ℚ)-1)*c.Q*c.level (c.r^2) (c.ratio^2) = 2 * (a : ℚ) := by
  refine ⟨(c.q : ℤ)*c.Q*c.s - (c.p : ℤ)^2*(c.s+c.u), ?_⟩
  have qeq : (c.Q : ℚ) = c.s * (c.q : ℚ) := by simp [Q, s, pow_succ]
  have := c.sQ
  have hq := c.qQ
  have pos := sub_pos.mpr (show (c.u : ℚ) < c.s by exact_mod_cast c.u_lt)
  push_cast
  rw [qeq, m, level, ratio, D_cast, r]
  push_cast
  field_simp
  ring

private theorem two_bids :
    ∃ (k : ℕ) (g : ℚ), g = c.pivot (c.ratio^2) + ((c.m : ℚ)^k - 1)*c.rise ∧
      c.level (c.r^2) (c.ratio^2) < g ∧ 2*c.P ≤ g ∧
      (∃ a : ℤ, c.Q*g = 2*(a : ℚ)) ∧
      (∃ a : ℤ, c.Q*(c.level (c.r^2) (c.ratio^2) +
          c.m*(g - c.level (c.r^2) (c.ratio^2))) = 2*(a : ℚ)) := by
  let L := c.level (c.r^2) (c.ratio^2)
  let C := c.pivot (c.ratio^2)
  let bound := max L (2*c.P)
  obtain ⟨k, above⟩ := pow_unbounded_of_one_lt ((bound-C)/c.rise + 1) c.m_gt
  let g := C + ((c.m : ℚ)^k - 1)*c.rise
  have big : bound < g := by
    have h := (div_lt_iff₀ c.rise_pos).mp (show (bound-C)/c.rise < (c.m : ℚ)^k - 1 by
      linarith)
    dsimp only [g]
    linarith
  have odd : Odd (c.m ^ k) := (show Odd c.m from ⟨c.q, rfl⟩).pow
  obtain ⟨n, hn⟩ := odd
  obtain ⟨a, ha⟩ := c.two_even
  let b := a + n*((c.q : ℤ)*(c.u : ℤ)^2-c.s-c.u)
  have even : c.Q*g = 2*(b : ℚ) := by
    have e : (c.m : ℚ)^k = 2*(n : ℚ)+1 := by exact_mod_cast hn
    dsimp only [g, C, b]
    rw [e]
    push_cast
    linear_combination ha + 2 * (n : ℚ) * c.rise_eq
  refine ⟨k, g, rfl, lt_of_le_of_lt (le_max_left ..) big,
    (le_max_right ..).trans big.le, ⟨b, even⟩, ?_⟩
  obtain ⟨d, hd⟩ := c.two_correction
  refine ⟨c.m*b-d, ?_⟩
  push_cast
  linear_combination (c.m : ℚ) * even - hd

theorem expansion (body : List TagLetter) :
    Plays (c.moves body) (dilate (c.r^2) c.m) := by
  obtain ⟨k, g, eqn, high, large, even, changed⟩ := c.two_bids
  have aux := (c.contraction body).pow k
  rw [dilate_pow, inv_pow] at aux
  have m := c.m_gt
  have mp : 0 < (c.m : ℚ)^k := by positivity
  have larger : 2*c.P ≤ c.level (c.r^2) (c.ratio^2) +
      c.m*(g - c.level (c.r^2) (c.ratio^2)) := by nlinarith
  refine c.harvest (c.play_two body even large) (c.play_two body changed larger) aux ?_
    (pow_pos c.ratio_pos _) high ?_
  · have := c.sQ
    simp [blank, dilate, Matrix.mul_apply, Fin.sum_univ_succ, eqn, pivot, rise]
    field_simp
    ring
  · simp [dilate, Matrix.det_fin_two, mp.ne']

theorem translation (body : List TagLetter) : Plays (c.moves body) (shift (-2*c.r)) := by
  have combine : dilate (c.r^2) c.m * dilate c.r (c.m : ℚ)⁻¹ = shift (-2*c.r) := by
    have hm : (0 : ℚ) < c.m := by linarith [c.m_gt]
    have hq := c.qQ
    have h : (c.q : ℚ) * (1-c.r) = 1 := by
      have succ : (c.p : ℚ) + 1 = c.q := by exact_mod_cast c.next
      unfold r
      field_simp
      linarith
    have size : (c.m : ℚ) = 2*c.q + 1 := by simp [m]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dilate, shift, Matrix.mul_apply, Fin.sum_univ_succ, hm.ne']
    have ident : (c.m : ℚ) * (1-c.r) * (1-(c.m : ℚ)⁻¹) = (c.m-1 : ℚ)*(1-c.r) := by
      field_simp
    rw [← mul_assoc, ident, size]
    linear_combination -2 * c.r * h
  rw [← combine]
  exact (c.expansion body).mul (c.contraction body)

end Radix
end MatrixMortality.FiveState
