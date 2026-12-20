import MatrixMortality.SpindleRack

/-! # A stack of unrestricted two-count tests -/

namespace MatrixMortality.Spindle

variable {x t : ℚ}

/-- The real and local conditions on the bottom of the stack. -/
structure Ground (x : ℚ) : Prop where
  toInside : Inside x
  localBound : ∀ e : Eye, e.size x ≤ 1

theorem Ground.bridge (h : Ground x) : Head (bridge x) := by
  have pair := drift_mono h.toInside.tick (by norm_num [Inside]) (tick_range h.toInside).2
  have upper : drift (tick x) ≤ 1/100 := le_trans pair (by norm_num [drift, turn, a, c])
  have lower : -1/10000 ≤ tick (drift (tick x)) := by
    rw [tick, show v = -6/751 by norm_num [v, u, d]]
    linarith only [upper]
  have high := turn_le h.toInside.tick.drift.tick (by norm_num [Inside])
    (tick_range h.toInside.tick.drift).2
  have low := turn_le (by norm_num [Inside]) h.toInside.tick.drift.tick lower
  have hs := (deep_tick h.localBound).drift h.toInside.tick
  exact ⟨le_trans (by norm_num [turn, a, c]) high,
    le_trans low (by norm_num [turn, a, c]), (deep_tick (shallow (.inl hs))).turn⟩

theorem Head.ground (h : Head t) : Ground t :=
  ⟨h.inside, shallow (.inr h.bright)⟩

theorem Ground.load (h : Ground x) : Loaded (turn (tick (tick (q*x)))) := by
  rw [← square h.toInside]
  exact ⟨h.bridge.ground.bridge, _, h.bridge, rfl⟩

/-- Either an empty stack or another address follows the turn. -/
structure Tail (x : ℚ) : Prop where
  inside : Inside x
  loaded : Loaded (turn x)

theorem Tail.empty : Tail 0 := by
  have g : Ground 0 :=
    ⟨by norm_num [Inside], fun e => e.zero.le.trans zero_le_one⟩
  exact ⟨g.toInside, by simpa only [tick, mul_zero] using g.load⟩

theorem Tail.cut (h : Tail x) (i j : ℕ) :
    Hit origin (address i j (turn x)) ↔ Fits i j ∧ Hit origin x := by
  rw [decode h.loaded i j]
  have lo : 1/4 ≤ turn x := by linarith only [h.loaded.lo]
  exact and_congr_right fun _ => ⟨fun w => cut_turn h.inside w lo, Hit.turn⟩

private theorem Head.packet (h : Head t) (i j : ℕ) :
    Ground (address (5*i+4) (5*j+5) t) := by
  have lim : |address (5*i+4) (5*j+5) t| ≤ 1/500 :=
    (h.size (show 4 ≤ 5*i+4 by omega) (show 5 ≤ 5*j+5 by omega)).trans (by norm_num [u,d])
  obtain ⟨l,r⟩ := abs_le.mp lim
  refine ⟨⟨by linarith only [l], by linarith only [r]⟩, ?_⟩
  intro e
  cases e with
  | two =>
    rw [h.two]
    exact pow_le_one₀ Eye.two.v_pos.le Eye.two.v_lt.le
  | three =>
    rw [h.three]
    exact pow_le_one₀ Eye.three.v_pos.le Eye.three.v_lt.le

/-- The padding costs four single ticks and two palindromes. Multiplying both
depths by five prevents the padding from repairing a failed comparison. -/
def push (i j : ℕ) (x : ℚ) : ℚ := address (5*i+8) (5*j+10) (turn x)

theorem Tail.push (h : Tail x) (i j : ℕ) : Tail (Spindle.push i j x) := by
  have g := h.loaded.toHead.packet i j
  rw [Spindle.push, tick_address, tick_address, latch_address]
  exact ⟨g.toInside.latch.tick.tick, g.load⟩

theorem pad (i j : ℕ) : Fits (5*i+8) (5*j+10) ↔ Fits i j := by
  unfold Fits
  omega

theorem Tail.test (h : Tail x) (i j : ℕ) :
    Hit origin (Spindle.push i j x) ↔ Fits i j ∧ Hit origin x := by
  rw [Spindle.push, h.cut, pad]

/-- A finite stack, with the first pair outermost. -/
def stack (x : ℚ) : List (ℕ × ℕ) → ℚ
  | [] => x
  | (i,j) :: s => push i j (stack x s)

theorem Tail.stack (h : Tail x) (s : List (ℕ × ℕ)) : Tail (Spindle.stack x s) := by
  induction s with
  | nil => exact h
  | cons p _ ih => exact ih.push p.1 p.2

theorem strip (h : Tail x) (s : List (ℕ × ℕ)) :
    Hit origin (stack x s) ↔ (∀ p ∈ s, Fits p.1 p.2) ∧ Hit origin x := by
  induction s with
  | nil => simp [stack]
  | cons p s ih =>
    rw [stack, (h.stack s).test, ih, ← and_assoc]
    simp

/-- Two fixed letters test every pair, with no restriction on the word. -/
theorem stack_iff (s : List (ℕ × ℕ)) :
    Hit origin (stack 0 s) ↔ ∀ p ∈ s, p.1 ≤ p.2 ∧ 2*p.2 ≤ 3*p.1 := by
  have h : Hit origin 0 := Hit.start
  simpa only [Fits, h, and_true] using strip Tail.empty s

end MatrixMortality.Spindle
