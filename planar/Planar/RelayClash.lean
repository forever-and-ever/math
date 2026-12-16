import Planar.RelayCharge

/-! # Close followers on an attempted increase -/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale

variable {g : Scale} {target n k i f j : Nat} {c : Clock} {r : Reading} {w b : Rat}

/-- A pulse whose numerator is a short echo. -/
theorem Head.double (c : Clock) (pos : 0 < f) (late : 0 < i) :
    Head c f 1 (c.echo i) (1 + c.Z^f*c.echo i) :=
  .unit pos (c.echo_low late) (c.echo_price i) (by decide)
    (low_more (low_one c) ((c.echo_price i).distant pos))
    ((Price.one.add ((c.echo_price i).shift f)).weaken (by decide))

private theorem Lens.early (lens : Lens g target c r)
    (pos : 0 < f) (wide : f < i) (near : i ≤ 2*beat) (high : beat < f)
    (hit : r (.positive 99) n ((c.Z^f*c.echo i - c.Z^i)/(1+c.Z^f*c.echo i))) :
    False := by
  let m := i-f
  have gap : 0 < m := Nat.sub_pos_of_lt wide
  have small : m < f := by unfold m; omega
  let b := 1+c.Z^f*c.echo i
  let u := c.echo i-c.Z^m
  have source := Head.double c pos (pos.trans wide)
  have low : Low c.z (c.Z^m) 0 := by
    simpa only [mul_one] using Price.one.distant (c := c) gap
  have head : Head c f 1 u b := Head.unit pos (low_less source.front low)
    ((c.echo_price _).sub (Price.power _ _)) (by decide) source.back source.den
  have line : c.Z^f * u = c.Z^f*c.echo i - c.Z^i := by
    unfold u
    rw [mul_sub, ← pow_add, Nat.add_sub_of_le wide.le]
  have run : r (.positive 99) n (c.Z^f*u/b) := by rw [line]; exact hit
  have next := (lens.positive (by decide : 99 < 100) head run).2.2
  let a := (1-c.Z^f)+c.Z^(f-m)*c.echo i
  have charge : Price c a 4 :=
    (Price.one.sub (Price.power c f)).add ((c.echo_price _).shift _)
  have quiet : Low c.z a 1 := by
    have step : Low c.z (c.Z^f) 0 := by
      simpa only [mul_one] using Price.one.distant (c := c) pos
    exact low_more (low_less (low_one c) step)
      ((c.echo_price i).distant (Nat.sub_pos_of_lt small))
  have check := Head.unit gap quiet charge (by decide) source.back source.den
  have diff : u-b = c.Z^m*(-a) := by
    have eq : c.Z^i = c.Z^m*c.Z^f := by rw [← pow_add, Nat.sub_add_cancel wide.le]
    have left : c.Z^m*c.Z^(f-m) = c.Z^f := by rw [← pow_add, Nat.add_sub_of_le small.le]
    unfold u b a
    rw [Clock.echo]
    linear_combination eq + (1+c.Z^i)*left
  have last : r (.negative 99) n (c.Z^m*(-a)/b) := by rw [← diff]; exact next
  have bad := (lens.negative (by decide : 99 ≤ 100) check.neg last).1.high
  unfold m at bad
  omega

/-- With no extra reflection or with two, the residual positive
correction is delayed by one or two beats. Neither is admissible,
even on the short initial progression. -/
theorem Lens.clash (lens : Lens g target c r)
    (high : beat < f) (pos : 0 < i) (near : i ≤ 2*beat) (off : f ≠ i)
    (run : r entry n (c.Z^f*(-c.echo i)/(1+c.Z^f*c.echo i))) : False := by
  have gap : 0 < f := (Nat.zero_le _).trans_lt high
  have h := Head.double c gap pos
  obtain ⟨_, _, l, _, tail⟩ := lens.negative (j := 100) (by decide) h.neg run
  have line : -c.echo i + (1+c.Z^f*c.echo i) = c.Z^f*c.echo i - c.Z^i := by
    rw [Clock.echo]; ring
  have hit : r (.positive 99) l ((c.Z^f*c.echo i - c.Z^i)/(1+c.Z^f*c.echo i)) := by
    rw [← line]; exact tail
  rcases lt_or_gt_of_ne off with first | later
  · exact lens.early gap first near high hit
  · let a := 1 - c.Z^(f-i)*c.echo i
    have low := low_less (low_one c) ((c.echo_price i).distant (Nat.sub_pos_of_lt later))
    have price := Price.one.sub ((c.echo_price i).shift (f-i))
    have test := Head.unit pos low price (by decide) h.back h.den
    have eq : c.Z^i*(-a) = c.Z^f*c.echo i - c.Z^i := by
      unfold a
      rw [mul_neg, mul_sub, mul_one, ← mul_assoc, ← pow_add, Nat.add_sub_of_le later.le]
      ring
    have last : r (.positive 99) l (c.Z^i*(-a)/(1+c.Z^f*c.echo i)) := by
      rw [eq]; exact hit
    have bad := (lens.positive (by decide : 99 < 100) test.neg last).2.1
    contradiction

/-- If the positive pulse was anticipated at the wrong gap, the
surviving mismatch is no later than the next short plan. -/
theorem Lens.anticipate (lens : Lens g target c r) (pos : 0 < k) (gap : 0 < j)
    (hit : r (.band .reflection) n ((c.Z^j*1-c.Z^beat*c.echo k)/c.echo k)) : j = beat := by
  have cost := c.echo_price k
  have den := cost.weaken (by decide : (2 : Int) ≤ 800)
  have low := c.echo_low pos
  rcases lt_trichotomy j beat with early | eq | late
  · have fresh := cost.distant (Nat.sub_pos_of_lt early)
    have test := Head.unit gap (low_less (low_one c) fresh)
      (Price.one.sub (cost.shift _)) (by decide) low den
    have line : c.Z^j*(1-c.Z^(beat-j)*c.echo k) = c.Z^j*1-c.Z^beat*c.echo k := by
      rw [mul_sub, ← mul_assoc, ← pow_add, Nat.add_sub_of_le early.le]
    rw [← line] at hit
    exact (not_lt_of_ge early.le (lens.space test hit)).elim
  · exact eq
  · have fresh := Price.one.distant (c := c) (Nat.sub_pos_of_lt late)
    have test := Head.unit (by decide : 0 < beat) (low_less low fresh)
      (cost.sub (Price.one.shift _)) (by decide) low den
    have line : c.Z^beat*(-(c.echo k - c.Z^(j-beat)*1)) =
        c.Z^j*1 - c.Z^beat*c.echo k := by
      rw [mul_neg, mul_sub, ← mul_assoc, ← pow_add, Nat.add_sub_of_le late.le]
      ring
    rw [← line] at hit
    exact (Nat.lt_irrefl _ (lens.space test.neg hit)).elim

end Planar.Relay
