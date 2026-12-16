import Planar.RelayPlay

/-! # From a halting run to an exact backward column -/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale Mortality OneCounter Compiler

variable {g : Scale} {c : Clock} {target k n j p m : Nat} {s : Cursor} {long : Bool}

theorem Play.translate (valid : Eligible g k) (win : Stored g c target (k+beat)) :
    Play g c target .rise (c.Z^k) (c.echo k) := by
  have high := valid.high
  have pos : 0 < k := (Nat.zero_le _).trans_lt high
  have room := valid.ready
  have home : Play g c target .home (c.Z^(k+beat)) (c.echo (k+beat)) :=
    pass (k+beat) (d := 1) (by simp) ⟨.inl rfl, by omega, by omega, rfl, rfl⟩
      (by unfold Clock.echo; push_cast; ring) win
  have first : Play g c target (.band .reflection) (c.Z^k)
      (c.echo k + c.Z^(k+beat)) :=
    fire k (d := -1) (.inr rfl) ⟨room, .inr (.inl ⟨valid.tag, .inr ⟨rfl, rfl⟩⟩)⟩
      (by unfold Clock.echo; push_cast; ring) (by unfold Clock.echo; ring) home
  have extra : Play g c target (.band .reflection) (-c.Z^(k+beat)) (c.echo k) :=
    wait beat ⟨by decide, rfl⟩ (by
      change (- -c.Z^(k+beat), c.echo k - -c.Z^(k+beat)) = _
      rw [neg_neg, sub_neg_eq_add, pow_add, mul_comm]) first
  have ask : Eligible g (k-beat+beat) := by rw [Nat.sub_add_cancel high.le]; exact valid
  have line : c.Z^k = c.Z^(k-beat)*(c.Z^beat*c.echo k + -c.Z^(k+beat)) := by
    have eq : c.Z^(k-beat)*c.Z^beat = c.Z^k := by
      rw [← pow_add, Nat.sub_add_cancel high.le]
    rw [Clock.echo, pow_add]
    linear_combination -eq
  obtain ⟨_, hit⟩ := extra
  exact ⟨_, line.symm ▸ Track.rise ask hit⟩

theorem Play.command (valid : Eligible g k) (pick : Choice g k s)
    (tail : Play g c target s (c.Z^k) (c.echo k)) :
    Play g c target (.negative 0) (-c.Z^k) (c.echo k) :=
  pass k (d := -1) (by simp) ⟨.inr rfl, (Nat.zero_le _).trans_lt valid.high,
    by decide, valid, rfl, by rw [if_pos rfl]; exact pick⟩
    (by unfold Clock.echo; push_cast; ring) tail

theorem Play.pairs (valid : Eligible g k)
    (tail : Play g c target (.negative 0) (-c.Z^k) (c.echo k))
    (le : j ≤ 100) : Play g c target (.negative j) (-c.Z^k) (c.echo k) := by
  induction j with
  | zero => exact tail
  | succ i ih =>
    have pos : 0 < k := (Nat.zero_le _).trans_lt valid.high
    refine pass k (d := -1) (t := .positive i) (u := c.Z^k) (by simp)
      ⟨.inr rfl, pos, le, valid, rfl, by simp⟩
      (by unfold Clock.echo; push_cast; ring) ?_
    exact pass k (d := 1) (by simp) ⟨.inl rfl, pos, le, valid, rfl, rfl⟩
      (by unfold Clock.echo; push_cast; ring) (ih (by omega))

theorem Stored.rise (valid : Eligible g k) (win : Stored g c target (k+beat)) :
    Stored g c target k :=
  Play.pairs valid (Play.command valid (.inr (.inl rfl)) (Play.translate valid win)) le_rfl

private theorem Play.enter (valid : g.Accept k) (tag : k%82 = 12)
    (arm : Play g c target (.arm long) (c.Z^k*sign long) (c.echo k)) :
    Play g c target (.negative 0) (-c.Z^k) (c.echo k) := by
  have good : Eligible g k := .inr valid
  cases long with
  | false =>
    refine command good (.inr (.inr (.inl ⟨valid, tag, rfl⟩))) ?_
    simpa only [show sign false = 1 by rfl, Int.cast_one, mul_one] using arm
  | true =>
    have pos : 0 < k := (Nat.zero_le _).trans_lt good.high
    exact command good (.inr (.inr (.inr rfl)))
      (pass k (d := 1) (by simp) ⟨.inl rfl, pos, valid, tag, rfl, rfl⟩
        (by rw [show sign true = -1 by rfl, Clock.echo]; push_cast; ring) arm)

theorem Stored.contract (valid : g.Accept (g.addr m))
    (space : 2*g.charge < p) (drop : Drop (m+g.shift) (p+g.charge))
    (win : Stored g c target (g.addr p)) : Stored g c target (g.addr m) := by
  obtain ⟨long, b, _, trade⟩ := trade_of_drop space drop
  have tall : 180*beat < b := by
    have high := trade.high
    have big := g.wide
    unfold floor charge at high
    unfold beat
    cases long <;> simp only [rate, Bool.false_eq_true, if_false, if_true] at high <;> omega
  have pay := Play.pay trade.high trade.paid win
  refine Play.pairs (.inr valid) (Play.enter valid trade.phase_in (long := long) ?_) le_rfl
  have ready : Play g c target (.band .reflection) (c.Z^(b*rate long)*sign long)
      (c.echo (b*rate long+b)) := by
    cases long with
    | false => exact (performance g c target).two tall trade.mark pay
    | true => exact (performance g c target).three tall trade.mark pay
  rw [trade.enter]
  exact Play.wait b ⟨by omega, tall, trade.mark⟩ (by
    change (_, _) = _
    rw [pow_add]; congr 1; ring) ready

theorem transmit (c : Clock) (start : 0 < target) (legal : Legal target)
    (walk : Reaches g.Jump target m) : Stored g c (g.addr target) (g.addr m) := by
  induction walk with
  | refl =>
    have ok : Eligible g (g.addr target) := .inr ⟨_, rfl, start, legal⟩
    exact Play.pairs ok ⟨_, .stop⟩ le_rfl
  | @tail before here _ step ih =>
    obtain ⟨allowed, big, move⟩ := step
    have ok : g.Accept (g.addr here) := ⟨_, rfl, big, allowed⟩
    rcases move with rfl | ⟨space, drop⟩
    · rw [addr_add] at ih
      exact ih.rise (.inr ok)
    · exact ih.contract ok space drop

theorem seed_reaches (g : Scale) : ∃ i, seed g + i*beat = g.addr stepSize := by
  let k := g.addr stepSize
  have tick : 0 < beat := by decide
  have tall : beat ≤ k := by have := g.deep stepSize; unfold k; omega
  have left : 1 ≤ k/beat := (Nat.le_div_iff_mul_le tick).mpr (by simpa)
  refine ⟨k/beat-1, ?_⟩
  change beat + k%beat + (k/beat-1)*beat = k
  rw [Nat.sub_mul, one_mul, mul_comm (k/beat), Nat.add_comm beat, Nat.add_assoc,
    Nat.add_sub_cancel' (by simpa only [mul_one] using Nat.mul_le_mul_left beat left),
    Nat.mod_add_div]

theorem Stored.start (win : Stored g c target (g.addr stepSize)) :
    Stored g c target (seed g) := by
  have beginning {k i : Nat} (lo : seed g ≤ k) (eq : k + i*beat = g.addr stepSize) :
      Stored g c target k := by
    induction i generalizing k with
    | zero =>
      have top : k = g.addr stepSize := by simpa using eq
      exact top.symm ▸ win
    | succ j ih =>
      have step : k+beat+j*beat = g.addr stepSize := by
        rw [Nat.add_right_comm, Nat.add_assoc, ← Nat.succ_mul]
        exact eq
      exact (ih (by omega) step).rise (.inl ⟨lo, _, eq⟩)
  obtain ⟨_, eq⟩ := seed_reaches g
  exact beginning le_rfl eq

/-- Exact equality of columns suffices for completeness. -/
theorem sing (g : Scale) (c : Clock) (i : Nat) (halt : SourceMachine.U2Halts i) :
    Play g c (g.addr (g.input i)) (.band .reflection) (-c.Z^(seed g)) 1 := by
  have opened := g.opened i
  have win := transmit c (stepSize_pos.trans opened.1) opened.2.1 ((g.exact_input i).mpr halt)
  exact Play.load (seed_tag g) le_rfl win.start

/-- Conversely, even a projective hit by an arbitrary path in the score
is enough to infer halting. -/
theorem score (g : Scale) (c : Clock) (i : Nat) :
    (∃ n, trace g c (g.addr (g.input i)) (.band .reflection) n (-c.Z^(seed g))) ↔
      SourceMachine.U2Halts i := by
  constructor
  · rintro ⟨n, run⟩
    have h := g.opened i
    exact (trace.lens c ⟨g.input i, rfl, stepSize_pos.trans h.1, h.2.1⟩).halts run
  · intro halt
    obtain ⟨n, exactHit⟩ := sing g c i halt
    exact ⟨n, n, le_rfl, _, _, exactHit, (div_one _).symm⟩

end Planar.Relay
