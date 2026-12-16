import Planar.RelayClash

/-! # The one legal increase -/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale

variable {g : Scale} {target n k j f m : Nat} {c : Clock} {r : Reading} {y : Rat}

theorem Eligible.tag (h : Eligible g k) : k%41 = 12 := by
  rcases h with ⟨_, i, eq⟩ | ⟨m, rfl, _⟩
  · have a := congrArg (fun x : Nat => x%41) eq
    rw [Nat.add_mod, Nat.mul_mod, show beat%41 = 0 by decide, mul_zero, Nat.zero_mod,
      add_zero, Nat.mod_mod, g.addr_tag] at a
    exact a
  · exact g.addr_tag m

private theorem bad_echo (lens : Lens g target c r)
    (room : beat < f) (pos : 0 < j) (near : j ≤ 2*beat) (off : f ≠ j)
    (tag : m%41 = 12) (den : y = 1 + c.Z^f*c.echo j)
    (hit : Expose target r n m 1 ((1-y)/y)) : False := by
  rcases hit.home tag with ⟨_, run⟩ | ⟨bad, _⟩
  · have line : 1-y = c.Z^f*(-c.echo j) := by rw [den]; ring
    rw [line, den] at run
    exact lens.clash room pos near off run
  · contradiction

/-- Even for a gap below four beats an increase uses exactly two
reflections, the second one a single beat after the first. -/
theorem Burst.rise (out : Burst c target r n (k+beat) ↑(-1 : Int) (c.echo k) (-1) j f y)
    (lens : Lens g target c r) (valid : Eligible g k) : j = 1 := by
  have tag : (k+beat)%41 = 12 := by
    rw [Nat.add_mod, valid.tag, show beat%41 = 0 by decide]
  have phase := out.phase.symm.trans tag
  have room := out.room
  have tick := beat_pos
  have dist := out.distance
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with rfl | one | rfl | many
  · obtain ⟨rfl, eq, hit⟩ := out.single
    have den : y = 1+c.Z^k*c.echo beat := by
      rw [eq, Clock.echo, Clock.echo, pow_add]
      push_cast
      ring
    have bad : Expose target r n (k+beat) 1 ((1-y)/y) := by
      simpa only [neg_neg, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hit
    exact (bad_echo lens valid.high (by decide : 0 < beat) (by omega)
      valid.high.ne' tag den bad).elim
  · exact one
  · have below : f ≠ 2*beat := by
      intro eq
      rw [eq] at phase
      exact (by decide : (2*beat)%41 ≠ 12) phase
    have den : y = 1+c.Z^f*c.echo (2*beat) := by
      refine mul_left_cancel₀ (c.echo_ne beat) ?_
      have size : k = f+beat := Nat.add_right_cancel (by rw [dist, two_mul, Nat.add_assoc])
      rw [out.sum, size, show flip 2 = -1 by rfl]
      unfold Clock.echo
      rw [two_mul, pow_add c.Z (f+beat+beat), pow_add c.Z (f+beat), pow_add c.Z f,
        pow_add c.Z beat]
      push_cast
      ring
    have bad : Expose target r n f 1 ((1-y)/y) := by
      simpa only [show flip 2 = -1 by rfl, neg_one_mul, neg_neg, Int.cast_neg,
        Int.cast_one, mul_neg, one_mul] using out.exit
    exact (bad_echo lens room (by decide : 0 < 2*beat) le_rfl below phase den bad).elim
  · have size := Nat.mul_le_mul_right beat many
    have quiet : Late c (f+beat+1) (c.echo k - 1) 1 := by
      rw [Clock.echo, add_sub_cancel_left]
      exact Late.power (by omega)
    have none := out.lone lens (.inr rfl) (.inl tag) quiet
    omega

theorem Lens.rise_at (lens : Lens g target c r) (valid : Eligible g k)
    (run : r .rise n (c.amount k)) : r entry n (-c.amount (k+beat)) := by
  have tick := beat_pos
  have size := valid.high
  have pos : 0 < k := by omega
  have step : r .rise n (c.Z^k*1/c.echo k) := by rw [mul_one]; exact run
  obtain ⟨t, small, _, hit⟩ := lens.rise (Head.stored c pos) step
  have right := lens.anticipate pos (Nat.sub_pos_of_lt small) hit
  have line : c.Z^(k-t)*1 - c.Z^beat*c.echo k = c.Z^(k+beat)*↑(-1 : Int) := by
    rw [right, Clock.echo, pow_add]
    push_cast
    ring
  have start : r (.band .reflection) n (c.Z^(k+beat)*↑(-1 : Int)/c.echo k) := by
    rw [← line]
    exact hit
  obtain ⟨j, f, y, out⟩ := Flash.burst lens.flash
    (Head.echo (by omega : 0 < k+beat) pos (.inr rfl)) start
  obtain rfl := out.rise lens valid
  have gap : f = k := by have := out.distance; omega
  subst f
  have den : y = c.echo (k+beat) := by
    refine mul_left_cancel₀ (c.echo_ne beat) ?_
    rw [out.sum, show flip 1 = 1 by rfl]
    unfold Clock.echo
    rw [pow_add c.Z (k+beat), pow_add c.Z k]
    push_cast
    ring
  have exit : Expose target r n k (-1) (c.amount (k+beat)) := by
    have line : (-1+y)/y = c.amount (k+beat) := by rw [den]; exact c.after_neg _
    rw [← line]
    simpa only [show flip 1 = 1 by rfl, one_mul, Int.cast_neg, Int.cast_one,
      neg_one_mul, sub_neg_eq_add] using out.exit
  rcases exit.home valid.tag with ⟨wrong, _⟩ | ⟨_, next | ⟨_, zero⟩⟩
  · contradiction
  · have rest : r .home n (c.Z^(k+beat)*1/c.echo (k+beat)) := by rw [mul_one]; exact next
    have tail := (lens.home (Head.stored c (by omega : 0 < k+beat)) rest).2.2
    rw [← c.after_pos]
    exact tail
  · exact (div_ne_zero (pow_ne_zero _ c.nz) (c.echo_ne _) zero).elim

end Planar.Relay
