import MatrixMortality.SpindleCut

/-! # The seven points upstream of zero -/

namespace MatrixMortality.Spindle

private def first := turn 0
private def second := turn first
private def third := tick second
private def fourth := turn third
private def fifth := tick fourth
private def sixth := turn fifth

private theorem last : turn sixth = 0 := by
  have h := latch (x := 0) (by norm_num [Inside])
  exact h.trans (mul_zero _)

private inductive Core : ℚ → Prop
  | zero : Core 0
  | one : Core first
  | two : Core second
  | three : Core third
  | four : Core fourth
  | five : Core fifth
  | six : Core sixth

variable {x y : ℚ} {o : Seed}

private theorem second_above : 1/15000 < second := by
  norm_num [second, first, turn, a, c]

private theorem third_below : third < -1/50000 := by
  norm_num [third, second, first, turn, tick, v, u, d, a, c]

private theorem fourth_above : 1/15000 < fourth := by
  norm_num [fourth, third, second, first, turn, tick, v, u, d, a, c]

private theorem fifth_below : fifth < -1/50000 := by
  norm_num [fifth, fourth, third, second, first, turn, tick, v, u, d, a, c]

private theorem sixth_above : 1/15000 < sixth := by
  norm_num [sixth, fifth, fourth, third, second, first, turn, tick, v, u, d, a, c]

private theorem escape (h : Core x) (hn : x ≠ 0) :
    x < -1/50000 ∨ 1/15000 < x := by
  cases h with
  | zero => exact False.elim (hn rfl)
  | one => right; norm_num [first, turn]
  | two => exact .inr second_above
  | three => exact .inl third_below
  | four => exact .inr fourth_above
  | five => exact .inl fifth_below
  | six => exact .inr sixth_above

private theorem retreat_tick (hx : Inside x) (h : Core (tick x)) : Core x := by
  have upper := (tick_range hx).2
  generalize e : tick x = z at h
  cases h with
  | zero =>
    have eq := tick_inj (show tick x = tick 0 from e.trans (mul_zero _).symm)
    exact eq.symm ▸ Core.zero
  | one => exact False.elim ((show 1/15000 < first by norm_num [first,turn]).not_ge (e ▸ upper))
  | two => exact False.elim (second_above.not_ge (e ▸ upper))
  | three => exact (tick_inj (show tick x = tick second from e)).symm ▸ Core.two
  | four => exact False.elim (fourth_above.not_ge (e ▸ upper))
  | five => exact (tick_inj (show tick x = tick fourth from e)).symm ▸ Core.four
  | six => exact False.elim (sixth_above.not_ge (e ▸ upper))

private theorem retreat_turn (hx : Hit o x) (h : Core (turn x)) : Core x := by
  have lower := turn_floor hx
  have z : Inside 0 := by norm_num [Inside]
  generalize e : turn x = y at h
  cases h with
  | zero =>
    have eq := turn_inj hx.inside z.drift.tick.turn.tick.turn (e.trans last.symm)
    exact eq.symm ▸ Core.six
  | one => exact (turn_inj hx.inside z e).symm ▸ Core.zero
  | two => exact (turn_inj hx.inside z.turn e).symm ▸ Core.one
  | three => exact False.elim (third_below.not_ge (e ▸ lower))
  | four => exact (turn_inj hx.inside z.drift.tick e).symm ▸ Core.three
  | five => exact False.elim (fifth_below.not_ge (e ▸ lower))
  | six => exact (turn_inj hx.inside z.drift.tick.turn.tick e).symm ▸ Core.five

private theorem retreat (w : Hit o x) (h : Core x) : Core o.point := by
  induction w with
  | start => exact h
  | tick h₀ ih => exact ih (retreat_tick h₀.inside h)
  | turn h₀ ih => exact ih (retreat_turn h₀ h)

/-- Of all the permitted seeds, only the origin can reach the origin. -/
theorem return_iff (o : Seed) : Hit o 0 ↔ o.point = 0 := by
  constructor
  · intro h
    by_contra e
    rcases escape (retreat h .zero) e with small | big
    · linarith only [small, o.lo]
    · linarith only [big, o.hi]
  · intro e
    exact e ▸ (Hit.start : Hit o o.point)

end MatrixMortality.Spindle
