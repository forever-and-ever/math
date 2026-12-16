import Planar.RelayDivision

/-!
# The first defect after an extra reflection

For any number of extras, the spurious negative pulse has the form
−Z^f W / B, with W = 1 and B = 1 + Z^beat through the beat.
This costs only a bounded number of terms after clearing the burst.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale

variable {g : Scale} {target n k j f : Nat} {c : Clock} {r : Reading} {d : Int}
  {x v b y w : Rat} {long : Bool}

theorem Expose.home (h : Expose target r n f d x) (tag : f%41 = 12) :
    (d = 1 ∧ r entry n x) ∨ (d = -1 ∧ (r .home n x ∨ f = target ∧ x = 0)) := by
  rcases h with ⟨_, _, _, rule, _⟩ | ⟨_, hit⟩ | ⟨time, _⟩
  · rw [show (f : Int)%41 = 12 by omega] at rule
    simp [burstExit] at rule
  · exact hit
  · rcases time with rfl | rfl <;> rw [timer_phase] at tag <;> contradiction

theorem Expose.timer (h : Expose target r n f d x) (tag : f%41 = fee long%41) :
    f = fee long ∧ r (.band .reflection) n x := by
  rcases h with ⟨_, _, _, rule, _⟩ | ⟨a, _⟩ | ⟨time, hit⟩
  · rw [show (f : Int)%41 = ↑(fee long%41) by omega, timer_phase] at rule
    cases long <;> simp [burstExit] at rule
  · rw [a, timer_phase] at tag
    cases long <;> contradiction
  · refine ⟨?_, hit⟩
    rcases time with rfl | rfl <;> cases long <;> simp only [timer_phase] at tag <;>
      first | rfl | contradiction

theorem Burst.once (out : Burst c target r n (fee long) v b d j f y) :
    j = 0 ∧ f = fee long := by
  have eq := (out.exit.timer out.phase.symm).1
  have dist := out.distance
  have pos := beat_pos
  exact ⟨(Nat.mul_eq_zero.mp (show j*beat = 0 by omega)).resolve_right (by omega), eq⟩

theorem Lens.tick (lens : Lens g target c r) (h : Head c (fee long) d v b)
    (run : r (.band .reflection) n (c.Z^(fee long)*v/b)) :
    r (.band .reflection) n ((-v + d*(b - c.Z^(fee long)*v))/(b - c.Z^(fee long)*v)) := by
  obtain ⟨j, f, y, out⟩ := Flash.burst lens.flash h run
  obtain ⟨rfl, rfl⟩ := out.once
  obtain ⟨_, eq, exit⟩ := out.single
  rw [← eq]
  exact (exit.timer rfl).2

theorem Lens.space (lens : Lens g target c r) (h : Head c k d v b)
    (run : r (.band .reflection) n (c.Z^k*v/b)) : beat < k := by
  obtain ⟨_, _, _, out⟩ := Flash.burst lens.flash h run
  exact out.room.trans_le (by rw [out.distance]; exact Nat.le_add_right _ _)

theorem Head.unit {m : Int} (pos : 0 < k) (low : Low c.z v 1) (light : Price c v m)
    (small : m ≤ 800) (den : Low c.z b 1) (cost : Price c b 800) :
    Head c k 1 v b :=
  ⟨pos, by decide, by decide, low, den, light.weaken small, cost⟩

theorem Head.neg (h : Head c k d v b) : Head c k (-d) (-v) b :=
  ⟨h.gap, neg_ne_zero.mpr h.nonzero, by rw [abs_neg]; exact h.small,
    low_neg h.front, h.back, h.num.neg, h.den⟩

/-- A bounded tail beyond a particular power. -/
def Late (c : Clock) (k : Nat) (x : Rat) (m : Int) :=
  ∃ u, x = c.Z^k*u ∧ Price c u m

theorem Late.weaken {a t : Nat} {s m : Int} (h : Late c a x s) (le : t ≤ a)
    (more : s ≤ m) : Late c t x m := by
  obtain ⟨u, rfl, cost⟩ := h
  refine ⟨c.Z^(a-t)*u, ?_, (cost.shift _).weaken more⟩
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le le]

theorem Late.power {t : Nat} (le : k ≤ t) : Late c k (c.Z^t) 1 :=
  Late.weaken (a := t) ⟨1, (mul_one _).symm, Price.one⟩ le le_rfl

theorem Late.price {m : Int} (h : Late c k x m) : Price c x m := by
  obtain ⟨_, rfl, cost⟩ := h
  exact cost.shift k

theorem Late.low {m : Int} (h : Late c k x m) (pos : 0 < k) : Low c.z x 0 := by
  obtain ⟨_, rfl, cost⟩ := h
  exact cost.distant pos

/-- The bit following a false pulse is independent of the length of the burst. -/
structure Defect (c : Clock) (w b : Rat) : Prop where
  front : Late c (beat+1) (w-1) 6
  back : Late c (beat+1) (b-c.echo beat) 20

private theorem fault_head (front : Late c (beat+1) (w-1) 6)
    (back : Late c (beat+1) (b-c.echo beat) 27) (pos : 0 < f) : Head c f 1 w b := by
  have hw : Low c.z w 1 := by
    simpa only [add_sub_cancel] using low_more (low_one c) (front.low (by omega))
  have hb : Low c.z b 1 := by
    simpa only [add_sub_cancel] using
      low_more (c.echo_low (show 0 < beat by decide)) (back.low (by omega))
  have a := Price.one.add front.price
  have e := (c.echo_price beat).add back.price
  rw [add_sub_cancel] at a e
  exact .unit pos hw a (by decide) hb (e.weaken (by decide))

theorem Defect.head (h : Defect c w b) (pos : 0 < f) : Head c f 1 w b :=
  fault_head h.front (h.back.weaken le_rfl (by decide)) pos

private theorem close_pulse (front : Late c (beat+1) (w-1) 6)
    (back : Late c (beat+1) (b-c.echo beat) 27) :
    ∃ u, b-w = c.Z^beat*u ∧ Head c beat 1 u b := by
  have step : 0 < beat := by decide
  have gap := fault_head front back step
  obtain ⟨a, first, left⟩ := front
  obtain ⟨z, last, right⟩ := back
  have small := right.sub left
  refine ⟨1 + c.Z^1*(z-a), ?_, Head.unit step (low_more (low_one c)
    (small.distant (by decide))) (Price.one.add (small.shift 1)) (by decide) gap.back gap.den⟩
  rw [Clock.echo, pow_succ] at last
  rw [pow_succ c.Z beat] at first
  rw [pow_one]
  linear_combination last - first

theorem Defect.second (h : Defect c w b) :
    ∃ u, b-w = c.Z^beat*u ∧ Head c beat 1 u b :=
  close_pulse h.front (h.back.weaken le_rfl (by decide))

theorem Defect.reflect (h : Defect c w b) (room : beat < f) :
    ∃ u, b - c.Z^f*(-w) - w = c.Z^beat*u ∧ Head c beat 1 u (b - c.Z^f*(-w)) := by
  have cost : Price c w 7 := by
    have e := Price.one.add h.front.price
    rw [add_sub_cancel] at e
    exact e
  have more : Late c (beat+1) (c.Z^f*w) 7 :=
    Late.weaken (a := f) ⟨w, rfl, cost⟩ room le_rfl
  obtain ⟨i, last, right⟩ := h.back
  obtain ⟨j, eq, rest⟩ := more
  exact close_pulse h.front ⟨i+j, by linear_combination last + eq, right.add rest⟩

end Planar.Relay
