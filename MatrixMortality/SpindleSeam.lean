import MatrixMortality.SpindleCut

/-! # The two boundary ambiguities -/

namespace MatrixMortality.Spindle

/-- Both the current head and its backup must fit this neighbourhood of 1. -/
structure Head (t : ℚ) : Prop where
  lo : 99999/100000 ≤ t
  hi : t ≤ 100001/100000
  bright : Bright t

variable {o : Seed}

variable {t x : ℚ}

theorem Head.inside (h : Head t) : Inside t := by
  unfold Inside
  constructor <;> linarith only [h.lo, h.hi]

theorem Head.pos (h : Head t) : 0 < t := by linarith only [h.lo]

theorem Head.negative (h : Head t) : tick t < -1/50000 := by
  norm_num [tick, v, u, d]
  linarith only [h.lo]

private theorem Head.top (h : Head t) (w : Hit o (tick (Spindle.drift t))) : Hit o t := by
  have m := drift_mono (by norm_num [Inside]) h.inside h.lo
  have lower : 1/4 ≤ Spindle.drift t :=
    le_trans (by norm_num [Spindle.drift, turn, a, c]) m
  have low : tick (Spindle.drift t) < -1/50000 := by
    norm_num [tick, v, u, d]
    linarith only [lower]
  have first := cut_turn h.inside.turn (cut_tick w low) lower
  have b₁ := turn_le h.inside (by norm_num [Inside]) h.hi
  have lt : 1/15000 < turn t := lt_of_lt_of_le (by norm_num [turn, a, c]) b₁
  rcases first.split with eq | ⟨y,hy,eq⟩ | ⟨y,hy,eq⟩
  · linarith only [o.hi,eq,lt]
  · exact False.elim (lt.not_ge (eq.symm ▸ (tick_range hy.inside).2))
  · exact (turn_inj h.inside hy.inside eq).symm ▸ hy

/-- A point in the real gap above all ticks, with depth one at 2
and greater depth at 3, has neither possible prefix. -/
private theorem gap (w : Hit o x) (lo : 1/15000 < x) (hi : x ≤ 1/500)
    (p : Eye.two.size x = Eye.two.size v) (r : Eye.three.size x < Eye.three.size v) :
    False := by
  rcases low_prefix w (by linarith only [o.hi,lo]) hi with ⟨s,hs,rfl⟩ | ⟨s,hs,rfl⟩
  · exact lo.not_ge (tick_range hs.inside).2
  · rcases hs.hook_depth with high | low
    · have hq : Eye.two.size q < Eye.two.size v := by
        rw [Eye.size_q, Eye.size_v]
        norm_num
      exact (p.symm.trans_le (high .two)).not_gt hq
    · exact r.ne (low .three)

/-- Undo a hook without assuming that the proposed residual is in the orbit interval. -/
theorem peel_hook (w : Hit o x) (eq : hook x = q*t) (den : warp*t+1 ≠ 0) :
    x = tick ((gain*t+shift)/(warp*t+1)) := by
  have h : t*(gain-warp*(x/v)) = x/v-shift := by
    refine mul_left_cancel₀ q_ne ?_
    rw [← mul_assoc, ← eq, hooked w.inside]
  unfold tick
  rw [← mul_div_assoc, eq_div_iff den]
  have clear : v*(t*(gain-warp*(x/v))) = v*(x/v-shift) := congrArg (v*·) h
  have hv := v_ne
  field_simp [hv] at clear
  linear_combination -clear

theorem Head.left (h : Head t) (w : Hit o x) (eq : hook x = q*(d*t)) : False := by
  have sm : ∀ e : Eye, e.size (d*t) ≤ 1 := by
    intro e
    rw [e.mul, h.bright, e.size_d]
    cases e <;> norm_num
  have lt : d*t ≤ -3/100 := by norm_num [d]; linarith only [h.lo]
  have gt : -1/20 ≤ d*t := by norm_num [d]; linarith only [h.hi]
  have den : 0 < warp*(d*t)+1 := by
    norm_num [warp, c, shift]
    linarith only [lt]
  have val := peel_hook w eq den.ne'
  let y := (gain*(d*t)+shift)/(warp*(d*t)+1)
  have yl : -1/20 ≤ y := by
    unfold y
    rw [le_div_iff₀ den]
    norm_num [gain, warp, c, shift]
    linarith only [gt]
  have yh : y ≤ -1/50 := by
    unfold y
    rw [div_le_iff₀ den]
    norm_num [gain, warp, c, shift]
    linarith only [lt]
  change x = tick y at val
  subst x
  refine gap w ?_ ?_ ?_ ?_
  · norm_num [tick, v, u, d]
    linarith only [yh]
  · norm_num [tick, v, u, d]
    linarith only [yl]
  · have unit : Eye.two.size (gain*(d*t)) = 1 := by
      rw [Eye.mul, Eye.size_gain, Eye.mul, h.bright, Eye.size_d]
      norm_num
    have low : Eye.two.size shift < Eye.two.size (gain*(d*t)) := by
      rw [unit, Eye.size_shift]
      exact Eye.v_lt _
    unfold tick y
    rw [Eye.mul, Eye.div, Eye.den _ (sm _), add_comm (gain*(d*t)), Eye.larger _ low,
      unit, div_one, mul_one]
  · have low : Eye.three.size (gain*(d*t)) ≤ Eye.three.size v := by
      rw [Eye.mul, Eye.size_gain, Eye.mul, Eye.size_d, h.bright, Eye.size_v]
      norm_num
    have hs := Eye.three.add_le low Eye.three.size_shift.le
    unfold tick y
    rw [Eye.mul, Eye.div, Eye.den _ (sm _), div_one]
    exact mul_lt_of_lt_one_right (Eye.v_pos _) (hs.trans_lt (Eye.v_lt _))

theorem Head.double (h : Head t) (w : Hit o (tick (tick t))) : Hit o t := by
  have pos : o.point < tick (tick t) := by
    norm_num [tick, v, u, d]
    linarith only [h.lo,o.hi]
  have hi : tick (tick t) ≤ 1/500 := le_trans
    (tick_range h.inside.tick).2 (by norm_num)
  rcases low_prefix w pos.ne' hi with ⟨s,hs,eq⟩ | ⟨s,hs,eq⟩
  · exact cut_tick ((tick_inj eq).symm ▸ hs) h.negative
  · have n (e : Eye) : e.size (hook s) = e.size v^2 := by
      rw [← eq, tick, tick, e.mul, e.mul, h.bright, mul_one, sq]
    rcases hs.hook_depth with high | low
    · have b := (n .three).symm.trans_le (high .three)
      have strict : Eye.three.size q < Eye.three.size v^2 := by
        rw [Eye.size_q, Eye.size_v]
        norm_num
      exact False.elim (strict.not_ge b)
    · have b := (n .two).symm.trans (low .two)
      have strict : Eye.two.size v^2 < Eye.two.size v := by rw [Eye.size_v]; norm_num
      exact False.elim (strict.ne b)

theorem Head.single (h : Head t) (w : Hit o (q*t)) : Hit o t := by
  have hi : q*t ≤ 1/500 := by norm_num [q, u, d]; linarith only [h.lo]
  have neg : q*t < o.point := by norm_num [q, u, d]; linarith only [o.lo,h.lo]
  rcases low_prefix w neg.ne hi with ⟨s,hs,eq⟩ | ⟨s,hs,eq⟩
  · have key : s = u*d^2*t := by
      refine (tick_inj ?_).symm
      rw [← eq]
      unfold tick v q
      ring
    subst s
    refine False.elim (gap hs ?_ ?_ ?_ ?_)
    · norm_num [u, d]; linarith only [h.lo]
    · norm_num [u, d]; linarith only [h.hi]
    · rw [Eye.mul, Eye.mul, Eye.pow, h.bright, Eye.size_d, Eye.size_u, Eye.size_v]
      norm_num
    · rw [Eye.mul, Eye.mul, Eye.pow, h.bright, Eye.size_d, Eye.size_u, Eye.size_v]
      norm_num
  · have key := hook_inj hs.inside h.inside.drift.tick (eq.symm.trans (latch h.inside).symm)
    exact h.top (key ▸ hs)

private theorem commute (x : ℚ) : q*tick x = tick (q*x) := by unfold tick; ring

theorem Head.shift (h : Head t) (w : Hit o (tick (q*t))) : Hit o (bridge t) := by
  have nz : tick (q*t) ≠ o.point := by
    norm_num [tick, v, u, d, q]
    linarith only [o.hi,h.lo]
  have hi := (tick_range h.inside.latch).2.trans (show (1:ℚ)/15000 ≤ 1/500 by norm_num)
  rcases low_prefix w nz hi with ⟨s,hs,eq⟩ | ⟨s,hs,eq⟩
  · exact (h.single ((tick_inj eq).symm ▸ hs)).bridge
  · have key := hook_inj hs.inside h.inside.tick.drift.tick
      ((eq.symm.trans (commute t).symm).trans (latch h.inside.tick).symm)
    exact (show Hit o (tick (drift (tick t))) from key ▸ hs).turn

/-- Crossing the seam between two clocks consumes a second tick.
Either order gives an address of the original head. -/
theorem Head.seam (h : Head t) (w : Hit o (tick (tick (q*t)))) : Hit o (bridge t) := by
  have nz : tick (tick (q*t)) ≠ o.point := by
    norm_num [tick, v, u, d, q]
    linarith only [o.lo,h.lo]
  have hi := (tick_range h.inside.latch.tick).2.trans (show (1:ℚ)/15000 ≤ 1/500 by norm_num)
  rcases low_prefix w nz hi with ⟨s,hs,eq⟩ | ⟨s,hs,eq⟩
  · exact h.shift ((tick_inj eq).symm ▸ hs)
  · have key := hook_inj hs.inside h.inside.tick.tick.drift.tick
      (eq.symm.trans (by rw [latch h.inside.tick.tick, commute, commute]))
    have lo : -1/500 ≤ tick (tick t) := by norm_num [tick, v, u, d]; linarith only [h.lo]
    have small : tick (tick t) ≤ 21/100 := (tick_range h.inside.tick).2.trans (by norm_num)
    exact (h.double (cut_band (key ▸ hs) lo small)).bridge

end MatrixMortality.Spindle
