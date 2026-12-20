import MatrixMortality.Spindle
import Mathlib.NumberTheory.Padics.PadicNorm

/-! # Two synchronized residue tests -/

namespace MatrixMortality.Spindle

/-- The two primes used for the depth test. -/
inductive Eye
  | two
  | three

namespace Eye

/-- Underlying prime. -/
def prime : Eye → ℕ
  | two => 2
  | three => 3

instance (e : Eye) : Fact e.prime.Prime := by cases e <;> exact ⟨by decide⟩

/-- Rational absolute value at a chosen prime. -/
def size (e : Eye) (x : ℚ) := padicNorm e.prime x

variable (e : Eye) {x y : ℚ}

theorem zero : e.size 0 = 0 := padicNorm.zero
theorem one : e.size 1 = 1 := padicNorm.one
theorem nonneg (x : ℚ) : 0 ≤ e.size x := padicNorm.nonneg _
theorem mul (x y : ℚ) : e.size (x*y) = e.size x*e.size y := padicNorm.mul _ _
theorem div (x y : ℚ) : e.size (x/y) = e.size x/e.size y := padicNorm.div _ _
theorem neg (x : ℚ) : e.size (-x) = e.size x := padicNorm.neg _

theorem pow (x : ℚ) (n : ℕ) : e.size (x^n) = e.size x^n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one]
  | succ n ih => rw [pow_succ, mul, ih, pow_succ]

theorem add_le {z : ℚ} (hx : e.size x ≤ z) (hy : e.size y ≤ z) :
    e.size (x+y) ≤ z := padicNorm.nonarchimedean.trans (max_le hx hy)

theorem larger (h : e.size x < e.size y) : e.size (x+y) = e.size y :=
  (padicNorm.add_eq_max_of_ne h.ne).trans (max_eq_right h.le)

private theorem free (n : ℕ) (h : ¬e.prime ∣ n) : e.size n = 1 :=
  (padicNorm.nat_eq_one_iff n).mpr h

theorem size_u : e.size u = (match e with | two => 1/2 | three => 1) := by
  have h : u = 2*(77/751) := by norm_num [u]
  have h₁ : e.size 77 = 1 := by simpa using e.free 77 (by cases e <;> decide)
  have h₂ : e.size 751 = 1 := by simpa using e.free 751 (by cases e <;> decide)
  rw [h, mul, div, h₁, h₂, div_self one_ne_zero, mul_one]
  cases e with
  | two => simpa [prime, size, one_div] using padicNorm.padicNorm_p_of_prime (p := two.prime)
  | three => simpa using three.free 2 (by decide)

theorem size_d : e.size d = (match e with | two => 1 | three => 1/3) := by
  have h : e.size 77 = 1 := by simpa using e.free 77 (by cases e <;> decide)
  rw [d, div, neg, h, div_one]
  cases e with
  | two => simpa using two.free 3 (by decide)
  | three =>
    simpa [prime, size, one_div] using padicNorm.padicNorm_p_of_prime (p := three.prime)

theorem size_v : e.size v = (match e with | two => 1/2 | three => 1/3) := by
  rw [v, mul, size_u, size_d]
  cases e <;> norm_num

theorem v_pos : 0 < e.size v := by rw [size_v]; cases e <;> norm_num

theorem v_lt : e.size v < 1 := by rw [size_v]; cases e <;> norm_num

theorem size_q : e.size q = e.size v ^ (match e with | two => 2 | three => 3) := by
  rw [q, mul, pow, pow, size_u, size_d, size_v]
  cases e <;> norm_num

theorem size_a : e.size a ≤ 1 := by
  have den : e.size 1416391474905458599 = 1 := by
    simpa using e.free 1416391474905458599 (by cases e <;> decide)
  rw [a, div, neg, den, div_one]
  simpa [size] using padicNorm.of_nat (p := e.prime) 1415939940543628201

theorem size_c : e.size c ≤ 1 := by
  have den : e.size 2006164810184860356187025126503042801 = 1 := by
    simpa using e.free 2006164810184860356187025126503042801 (by cases e <;> decide)
  rw [c, div, neg, den, div_one]
  simpa [size] using padicNorm.of_nat (p := e.prime) 1924835848333433405812882306774354528

theorem size_gain : e.size gain = 1 := by
  have den : e.size 811606675108770467612131 = 1 := by
    simpa using e.free 811606675108770467612131 (by cases e <;> decide)
  rw [gain, div, den, div_one]
  simpa using e.free 798844189750756882491331 (by cases e <;> decide)

theorem size_shift : e.size shift = e.size v := by
  have h : shift = -v * (798846208238153555294599/811606675108770467612131) := by
    norm_num [shift, v, u, d]
  have num : e.size 798846208238153555294599 = 1 := by
    simpa using e.free 798846208238153555294599 (by cases e <;> decide)
  have den : e.size 811606675108770467612131 = 1 := by
    simpa using e.free 811606675108770467612131 (by cases e <;> decide)
  rw [h, mul, neg, div, num, den, div_one, mul_one]

theorem size_warp : e.size warp < 1 := by
  rw [warp, mul, size_shift]
  exact lt_of_le_of_lt (mul_le_of_le_one_left e.v_pos.le e.size_c) e.v_lt

theorem small_turn (h : e.size x ≤ e.size v) : e.size (turn x) = 1 := by
  have aux (k : ℚ) (hk : e.size k ≤ 1) : e.size (k*x+1) = 1 := by
    have h' : e.size (k*x) < e.size 1 := by
      rw [mul, one]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (e.nonneg x) hk) (h.trans_lt e.v_lt)
    exact (e.larger h').trans e.one
  rw [turn, div, aux a e.size_a, aux c e.size_c, div_one]

theorem den (h : e.size x ≤ 1) : e.size (warp*x+1) = 1 := by
  have h' : e.size (warp*x) < e.size 1 := by
    rw [mul, one]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (e.nonneg _) h) e.size_warp
  exact (e.larger h').trans e.one

theorem small_drift (hx : Inside x) (h : e.size x ≤ e.size v) :
    e.size (drift x) ≤ e.size v := by
  rw [drift_eq hx, div, den e (h.trans e.v_lt.le), div_one]
  exact e.add_le (by rw [mul, size_gain, one_mul]; exact h) e.size_shift.le

theorem unit_drift (hx : Inside x) (h : e.size x = 1) : e.size (drift x) = 1 := by
  have hs : e.size shift < e.size (gain*x) := by
    rw [mul, size_gain, h, one_mul, size_shift]
    exact e.v_lt
  rw [drift_eq hx, div, den e h.le, div_one, add_comm, e.larger hs, mul, size_gain, h, one_mul]

end Eye

/-- Divisible by both 2 and 3 in the respective local rings. -/
def Deep (x : ℚ) : Prop := ∀ e : Eye, e.size x ≤ e.size v

/-- A unit at both primes. -/
def Bright (x : ℚ) : Prop := ∀ e : Eye, e.size x = 1

variable {x : ℚ}

theorem Deep.turn (h : Deep x) : Bright (turn x) := fun e => e.small_turn (h e)

theorem Deep.drift (h : Deep x) (hx : Inside x) : Deep (drift x) :=
  fun e => e.small_drift hx (h e)

theorem Bright.drift (h : Bright x) (hx : Inside x) : Bright (drift x) :=
  fun e => e.unit_drift hx (h e)

theorem deep_tick (h : ∀ e : Eye, e.size x ≤ 1) : Deep (tick x) := by
  intro e
  rw [tick, e.mul]
  exact mul_le_of_le_one_right e.v_pos.le (h e)

theorem shallow (h : Deep x ∨ Bright x) (e : Eye) : e.size x ≤ 1 := by
  rcases h with h | h
  · exact (h e).trans e.v_lt.le
  · exact (h e).le

/-- A source small enough not to interrupt either real boundary test. -/
structure Seed where
  /-- Starting point of the orbit. -/
  point : ℚ
  lo : -1/10^12 ≤ point
  hi : point ≤ 1/10^12
  deep : Deep point

/-- Source fixed by both clocks. -/
def origin : Seed := ⟨0, by norm_num, by norm_num, fun e => e.zero.le.trans e.v_pos.le⟩

theorem Seed.inside (o : Seed) : Inside o.point :=
  ⟨le_trans (by norm_num) o.lo, o.hi.trans (by norm_num)⟩

/-- The unrestricted orbit, from the indicated seed. -/
inductive Hit (o : Seed) : ℚ → Prop
  | start : Hit o o.point
  | tick {x : ℚ} : Hit o x → Hit o (tick x)
  | turn {x : ℚ} : Hit o x → Hit o (turn x)

variable {o : Seed}

theorem Hit.inside (h : Hit o x) : Inside x := by
  induction h with
  | start => exact o.inside
  | tick _ ih => exact ih.tick
  | turn _ ih => exact ih.turn

theorem Hit.drift (h : Hit o x) : Hit o (drift x) := h.turn.turn

theorem Hit.hook (h : Hit o x) : Hit o (hook x) := h.turn.tick.drift

theorem Hit.bridge (h : Hit o x) : Hit o (bridge x) := h.tick.drift.tick.turn

theorem Hit.split (h : Hit o x) :
    x = o.point ∨ (∃ t, Hit o t ∧ x = Spindle.tick t) ∨ ∃ t, Hit o t ∧ x = Spindle.turn t := by
  cases h with
  | start => exact .inl rfl
  | tick h => exact .inr (.inl ⟨_, h, rfl⟩)
  | turn h => exact .inr (.inr ⟨_, h, rfl⟩)

theorem Hit.latch (h : Hit o x) : Hit o (q*x) := (Spindle.latch h.inside) ▸ h.drift.tick.hook

theorem Hit.colour (h : Hit o x) :
    Deep x ∧ Bright (Spindle.turn x) ∨ Bright x ∧ Deep (Spindle.turn x) := by
  induction h with
  | start => exact .inl ⟨o.deep, o.deep.turn⟩
  | tick _ ih =>
    have ht := deep_tick (shallow (ih.imp And.left And.left))
    exact .inl ⟨ht, ht.turn⟩
  | turn h ih =>
    rcases ih with ⟨a,b⟩ | ⟨a,b⟩
    · exact .inr ⟨b, a.drift h.inside⟩
    · exact .inl ⟨b, a.drift h.inside⟩

theorem Hit.integral (h : Hit o x) : ∀ e : Eye, e.size x ≤ 1 :=
  shallow (h.colour.imp And.left And.left)

theorem Deep.hook (h : Deep x) (hx : Inside x) (e : Eye) : e.size (hook x) ≤ e.size q := by
  have hi : e.size (x/v) ≤ 1 := by
    rw [e.div]
    exact (div_le_one e.v_pos).mpr (h e)
  have hd : e.size (gain-warp*(x/v)) = 1 := by
    have lt : e.size (-(warp*(x/v))) < e.size gain := by
      rw [e.neg, e.mul, e.size_gain]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (e.nonneg _) hi) e.size_warp
    rw [sub_eq_add_neg, add_comm, e.larger lt, e.size_gain]
  have hn : e.size (x/v-shift) ≤ 1 := by
    rw [sub_eq_add_neg]
    exact e.add_le hi (by rw [e.neg, e.size_shift]; exact e.v_lt.le)
  calc
    e.size (Spindle.hook x) = e.size (Spindle.hook x*(gain-warp*(x/v))) := by
      rw [e.mul, hd, mul_one]
    _ ≤ e.size q := by
      rw [hooked hx, e.mul]
      exact mul_le_of_le_one_right (e.nonneg _) hn

theorem sharp_drift (h : Deep x) (hx : Inside x) (e : Eye) :
    e.size (drift (tick x)) = e.size v := by
  have ht : e.size (tick x) < e.size v := by
    rw [tick, e.mul]
    exact mul_lt_of_lt_one_right e.v_pos ((h e).trans_lt e.v_lt)
  have hg : e.size (gain*tick x) < e.size shift := by
    rw [e.mul, e.size_gain, one_mul, e.size_shift]
    exact ht
  rw [drift_eq hx.tick, e.div, e.den (ht.trans e.v_lt).le, div_one, e.larger hg, e.size_shift]

/-- A hook either exposes the full cost of the palindrome, or costs exactly one
unit at each prime. The branch is the same at both primes. -/
theorem Hit.hook_depth (h : Hit o x) :
    (∀ e : Eye, e.size (Spindle.hook x) ≤ e.size q) ∨
    (∀ e : Eye, e.size (Spindle.hook x) = e.size v) := by
  rcases h.colour with ⟨l,_⟩ | ⟨_,l⟩
  · exact .inl (l.hook h.inside)
  · exact .inr (sharp_drift l h.inside.turn)

end MatrixMortality.Spindle
