import Planar.RelayTimebase

/-!
# Geometric control of a reel of any length
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)
open MatrixMortality ReturnHinge

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

/-- Signal from the first i regular ticks only. -/
def Reel.tally (r : Reel) (m : Rig) (i : ℕ) :=
  ∑ j ∈ Finset.range i, m.Z^(j+1)*(r.note j).digit

theorem Reel.tally_step (r : Reel) (m : Rig) (i : ℕ) :
    r.tally m (i+1) = r.tally m i + m.Z^(i+1)*(r.note i).digit :=
  Finset.sum_range_succ ..

theorem Reel.tally_zero (r : Reel) (m : Rig) : r.tally m 0 = 0 := by simp [tally]

theorem Reel.tally_end (r : Reel) (m : Rig) :
    r.signal m.clock = r.tally m r.last + m.Z^(r.last+1)*
      ((r.note r.last).digit+forecast m.clock r.later) := by
  change r.tally m (r.last+1) + m.Z^(r.last+1)*_ = _
  rw [tally_step,mul_add,add_assoc]

namespace Booked

variable {r : Reel} (v : Booked g target r) (m : Rig) {i : ℕ}
include v

theorem cost (hi : i ≤ r.last) : Meter m.place 1 (r.note i).digit := by
  refine ⟨m.place.cast _,?_⟩
  rcases v.trit hi with eq|eq|eq <;> rw [eq] <;> norm_num

theorem remainder (hi : i ≤ r.last) : ∃ x, Meter m.place 2 x ∧
    r.signal m.clock = r.tally m i + m.Z^(i+1)*x := by
  induction hi using Nat.decreasingInduction with
  | self =>
    refine ⟨_,((v.cost m le_rfl).add (m.ahead_cost r.later)).relax (by norm_num),r.tally_end m⟩
  | of_succ i le ih =>
    obtain ⟨x,paid,line⟩ := ih
    have charge := (v.cost m (Nat.le_of_succ_le le)).add (m.clock_cost.mul paid)
    refine ⟨_,charge.relax (by norm_num),?_⟩
    rw [line,Reel.tally_step,pow_succ _ (i+1),mul_add,add_assoc,mul_assoc]

theorem remainder_bound (hi : i ≤ r.last) :
    Behind m 2 (m.plate.frame*instant i:ℕ) (r.signal m.clock - r.tally m i) := by
  obtain ⟨x,pay,eq⟩ := v.remainder m hi
  rw [eq,add_sub_cancel_left]
  exact offset_cost pay le_rfl

theorem silent (high : 180*beat ≤ target) (hi : i < beat) : r.tally m i = 0 := by
  have long : beat ≤ r.last+1 := by have := v.length; omega
  refine Finset.sum_eq_zero fun j mem => ?_
  have lt := Finset.mem_range.mp mem
  have blank : (r.note j).digit = 0 := by
    by_contra hit
    have := v.first high (by omega : j ≤ r.last) hit
    unfold seed at this
    omega
  rw [blank,Int.cast_zero,mul_zero]

theorem opening_bound (high : 180*beat ≤ target) :
    Behind m 2 (m.plate.frame*spanBeat:ℕ) (r.signal m.clock) := by
  have up := Shuttle.Scale.beat_pos
  have hi : beat-1 ≤ r.last := by have := v.length; omega
  have bound := v.remainder_bound m hi
  rw [v.silent m high (by omega),sub_zero,instant,Nat.sub_add_cancel (by omega)] at bound
  exact bound

end Booked

end

end Planar.Relay
