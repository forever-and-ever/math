import Planar.RelayDefect

/-! # No extra reflection in a load or a timer -/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale

variable {g : Scale} {target n k j f : Nat} {c : Clock} {r : Reading} {d : Int}
  {x b y w : Rat} {long : Bool}

private theorem charge {m : Int} (p : Price c x m) (unit : d = 1 ∨ d = -1) :
    Price c ((d : Rat)*x) m := by
  rcases unit with rfl | rfl
  · rw [Int.cast_one, one_mul]
    exact p
  · rw [Int.cast_neg, Int.cast_one, neg_one_mul]
    exact p.neg

private theorem square (unit : d = 1 ∨ d = -1) : (d : Rat)^2 = 1 := by
  rcases unit with rfl | rfl <;> norm_num

/-- Before the first pulse the initial denominator is quiet through f+h.
If a short plan was used, the next two terms are forced. -/
theorem Burst.defect (out : Burst c target r n k d b d j f y)
    (unit : d = 1 ∨ d = -1) (more : j ≠ 0)
    (quiet : Late c (f+beat+1) (b-1) 1) :
    ∃ w, Defect c w (c.echo beat*y) ∧
      Expose target r n f (flip j*d) (c.Z^f*(-w)/(c.echo beat*y)) := by
  obtain ⟨u, eq, cost⟩ := quiet
  have size := Nat.mul_le_mul_right beat (show 1 ≤ j by omega)
  have dist := out.distance
  have room := out.room
  have tick := beat_pos
  have bound : f+beat+1 ≤ k+beat := by omega
  obtain ⟨v, delay, price⟩ := Late.power (c := c) bound
  let a := flip j*d
  have dir : a = 1 ∨ a = -1 := by
    unfold a
    rcases flip_sign j with e | e <;> rcases unit with rfl | rfl <;> omega
  let t := (a : Rat)*(c.echo beat*u) - (flip j : Rat)*v
  have light : Price c t 6 := ((charge (cost.echo beat) dir).sub (price.flip j)).weaken (by decide)
  let w := 1 + c.Z^(beat+1)*t
  have small : Price c w 7 := Price.one.add (light.shift _)
  have sum : c.echo beat*y = c.echo beat + c.Z^f*((a : Rat)*w) := by
    have split : c.Z^(f+beat+1) = c.Z^f*c.Z^(beat+1) := by rw [← pow_add, Nat.add_assoc]
    have e : b = 1+c.Z^f*c.Z^(beat+1)*u := by rw [← split]; linear_combination eq
    rw [out.sum, e, delay, split]
    unfold w t
    have one := square dir
    have two : (flip j : Rat)^2 = 1 := square (flip_sign j).symm
    rw [sub_mul, show (flip j : Rat)*c.Z^f * d = (a : Rat)*c.Z^f by unfold a; push_cast; ring,
        show (c.Z^f*c.Z^(beat+1)*v)*d =
          c.Z^f*c.Z^(beat+1)*v*((a : Rat)*(flip j : Rat)) by
            unfold a
            push_cast
            linear_combination -c.Z^f*c.Z^(beat+1)*v*d*two]
    linear_combination -c.Z^f*c.Z^(beat+1)*c.echo beat*u*one
  have front : Late c (beat+1) (w-1) 6 :=
    ⟨t, by unfold w; ring, light⟩
  have back : Late c f (c.echo beat*y-c.echo beat) 7 :=
    ⟨(a : Rat)*w, by rw [sum, add_sub_cancel_left], charge small dir⟩
  refine ⟨w, ⟨front, back.weaken room (by decide)⟩, ?_⟩
  have line : ((flip j : Rat)*d - ↑(flip j*d)*y)/y = c.Z^f*(-w)/(c.echo beat*y) := by
    have sq := square dir
    have same : (flip j : Rat)*d = (a : Rat) := by unfold a; push_cast; rfl
    rw [same]
    have num : c.echo beat*((a : Rat) - ↑(flip j*d)*y) = c.Z^f*(-w) := by
      change c.echo beat*((a : Rat) - (a : Rat)*y) = _
      linear_combination -(a : Rat)*sum - c.Z^f*w*sq
    rw [← num, mul_div_mul_left _ _ (c.echo_ne _)]
  rw [← line]
  exact out.exit

private theorem Defect.register (fault : Defect c w b) (lens : Lens g target c r)
    (room : beat < f) (tag : f%41 = 12)
    (hit : Expose target r n f d (c.Z^f*(-w)/b)) : False := by
  have head := fault.head (Nat.zero_le beat |>.trans_lt room)
  rcases hit.home tag with ⟨_, enter⟩ | ⟨_, run | ⟨_, zero⟩⟩
  · obtain ⟨_, _, l, _, next⟩ := lens.negative (j := 100) (by decide) head.neg enter
    change r (.positive 99) l ((-w+b)/b) at next
    obtain ⟨v, eq, high⟩ := fault.second
    rw [neg_add_eq_sub, eq] at next
    have bad := (lens.positive (by decide : 99 < 100) high next).1.high
    exact (Nat.lt_irrefl _ bad)
  · have bad := (lens.home head.neg run).2.1
    contradiction
  · exact div_ne_zero (mul_ne_zero (pow_ne_zero _ c.nz)
      (neg_ne_zero.mpr (low_ne head.front))) (low_ne head.back) zero

private theorem Defect.timer (fault : Defect c w b) (lens : Lens g target c r)
    (hit : r (.band .reflection) n (c.Z^(fee long)*(-w)/b)) : False := by
  have room : beat < fee long := by have := fee_far long; omega
  have run := lens.tick (fault.head (by omega : 0 < fee long)).neg hit
  obtain ⟨v, eq, head⟩ := fault.reflect room
  have sign : - -w + ↑(-(1 : Int))*(b-c.Z^(fee long)*(-w)) = c.Z^beat*(-v) := by
    push_cast
    linear_combination -eq
  rw [sign] at run
  exact Nat.lt_irrefl _ (lens.space head.neg run)

theorem Burst.lone (out : Burst c target r n k d b d j f y) (lens : Lens g target c r)
    (unit : d = 1 ∨ d = -1) (land : k%41 = 12 ∨ ∃ long, k%41 = fee long%41)
    (quiet : Late c (f+beat+1) (b-1) 1) : j = 0 := by
  by_contra more
  obtain ⟨_, fault, hit⟩ := out.defect unit more quiet
  rcases land with tag | ⟨l, tag⟩
  · exact fault.register lens out.room (out.phase.symm.trans tag) hit
  · obtain ⟨rfl, timer⟩ := hit.timer (out.phase.symm.trans tag)
    exact fault.timer lens timer

end Planar.Relay
