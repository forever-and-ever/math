import MatrixMortality.SpindleEye

/-! # Real separation of the low prefixes -/

namespace MatrixMortality.Spindle

variable {o : Seed}

variable {x y : ℚ}

theorem tick_range (hx : Inside x) : -1/125 ≤ tick x ∧ tick x ≤ 1/15000 := by
  norm_num [tick, v, u, d]
  constructor <;> linarith only [hx.1, hx.2]

theorem turn_high (h : Hit o x) (hx : 1/4 ≤ x) : ∃ t, Hit o t ∧ x = turn t := by
  rcases h.split with rfl | ⟨t,ht,rfl⟩ | w
  · linarith only [o.hi,hx]
  · linarith only [hx, (tick_range ht.inside).2]
  · exact w

theorem cut_turn (hx : Inside x) (h : Hit o (turn x)) (hi : 1/4 ≤ turn x) : Hit o x := by
  obtain ⟨t,ht,eq⟩ := turn_high h hi
  exact (turn_inj hx ht.inside eq).symm ▸ ht

theorem twice (l : Hit o x) (hi : turn x ≤ 1/4) :
    ∃ t, Hit o t ∧ x = turn t := by
  rcases l.split with rfl | ⟨t,ht,rfl⟩ | w
  · have m := turn_le o.inside (by norm_num [Inside]) o.hi
    exact False.elim (((show 1/4 < turn (1/10^12) by norm_num [turn, a, c]).trans_le m).not_ge hi)
  · have m := turn_le ht.inside.tick (by norm_num [Inside]) (tick_range ht.inside).2
    have c₀ : 1/4 < turn (1/15000) := by norm_num [turn, a, c]
    exact False.elim ((c₀.trans_le m).not_ge hi)
  · exact w

theorem turn_floor (h : Hit o x) : -1/50000 ≤ turn x := by
  by_contra! lo
  obtain ⟨s,hs,rfl⟩ := twice h (by linarith only [lo])
  have m := drift_mono (by norm_num [Inside]) hs.inside hs.inside.1
  have c₀ : -1/50000 ≤ drift (-1/125) := by norm_num [drift, turn, a, c]
  exact (c₀.trans m).not_gt lo

theorem start_tick (h : Hit o x) (lo : x < -1/50000) : ∃ t, Hit o t ∧ x = tick t := by
  rcases h.split with rfl | w | ⟨t,ht,rfl⟩
  · linarith only [o.lo,lo]
  · exact w
  · exact False.elim (lo.not_ge (turn_floor ht))

theorem cut_tick (h : Hit o (tick x)) (lo : tick x < -1/50000) : Hit o x := by
  obtain ⟨t,ht,eq⟩ := start_tick h lo
  exact (tick_inj eq).symm ▸ ht

theorem cut_drift (hx : Inside x) (h : Hit o (drift x))
    (lo : 1/15000 < drift x) (hi : drift x ≤ 1/4) : Hit o x := by
  rcases h.split with eq | ⟨t,ht,eq⟩ | ⟨t,ht,eq⟩
  · linarith only [o.hi, eq,lo]
  · exact False.elim (lo.not_ge (eq.symm ▸ (tick_range ht.inside).2))
  · obtain ⟨s,hs,es⟩ := twice ht (eq ▸ hi)
    have key : drift x = drift s := eq.trans (congrArg turn es)
    exact (drift_inj hx hs.inside key).symm ▸ hs

/-- Below the real gap, the only alternatives to a tick are hooks. -/
theorem low_prefix (h : Hit o x) (hn : x ≠ o.point) (hi : x ≤ 1/500) :
    (∃ t, Hit o t ∧ x = tick t) ∨ ∃ t, Hit o t ∧ x = hook t := by
  rcases h.split with h₀ | w | ⟨t,ht,rfl⟩
  · exact False.elim (hn h₀)
  · exact .inl w
  · obtain ⟨s,hs,rfl⟩ := twice ht (by linarith only [hi])
    have lt : s < -1/200 := by
      by_contra! h'
      have m := drift_mono (by norm_num [Inside]) hs.inside h'
      have c₀ : 1/500 < drift (-1/200) := by norm_num [drift, turn, a, c]
      exact (c₀.trans_le m).not_ge hi
    obtain ⟨w,hw,rfl⟩ := start_tick hs (by linarith only [lt])
    have big : 1/4 ≤ w := by
      have small : -6/751*w < -1/200 := by
        convert lt using 1
        norm_num [tick, v, u, d]
      linarith only [small]
    obtain ⟨z,hz,rfl⟩ := turn_high hw big
    exact .inr ⟨z,hz,rfl⟩

theorem drift_band (lo : -1/500 ≤ x) (hi : x ≤ 21/100) :
    1/200 ≤ drift x ∧ drift x ≤ 1/4 := by
  have hx : Inside x := by
    unfold Inside
    constructor <;> linarith only [lo,hi]
  refine ⟨le_trans ?_ (drift_mono (by norm_num [Inside]) hx lo),
    le_trans (drift_mono hx (by norm_num [Inside]) hi) ?_⟩
  · norm_num [drift, turn, a, c]
  · norm_num [drift, turn, a, c]

/-- The real separation strips a complete function F∘YY, not just its first letter. -/
theorem cut_band (h : Hit o (tick (drift x))) (lo : -1/500 ≤ x) (hi : x ≤ 21/100) : Hit o x := by
  obtain ⟨l,k⟩ := drift_band lo hi
  have neg : tick (drift x) < -1/50000 := by
    norm_num [tick, v, u, d]
    linarith only [l]
  have hx : Inside x := by
    unfold Inside
    constructor <;> linarith only [lo,hi]
  exact cut_drift hx (cut_tick h neg) (by linarith only [l]) k

end MatrixMortality.Spindle
