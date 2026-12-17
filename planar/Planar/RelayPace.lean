import Planar.RelayDriver

/-!
# Frame margins for the high response

The integer part of a column shift is fixed before building the
circuit. Digits inside a frame do not change which edge of the finite
graph supplies a control bit.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale MatrixMortality ReturnHinge HeptagonalRelay

namespace Pace

/-- The frame count in one beat. -/
def H : ℤ := spanBeat

/-- Whole frames in the delay between consecutive train members. -/
def J : ℤ := 95*H/100

/-- Frame part of an early correction delay. -/
def early : ℤ := 20*H/100

/-- Frame part of a late correction delay. -/
def late : ℤ := 99*H/100

/-- The maximum advance of an event past the gate. -/
def headroom : ℤ := 1863*H/1000

/-- Earliest pulse after launch removal. -/
def clearance : ℤ := 1862*H/1000

theorem order : 100 < early ∧ early+100 < J ∧ J+100 < late ∧ late+100 < H := by
  decide

theorem positive : 0 < J := by decide

theorem high : 100 < H := by decide

theorem margins : H+100 < clearance ∧ headroom+100 < 2*J ∧
    (Plan.lead:ℤ) ≥ 6*J + H + 100 ∧ late+100 < H := by decide

theorem clipped : (Plan.horizon:ℤ) = 300*H := by
  rw [Plan.horizon,H,Nat.cast_mul,Nat.cast_ofNat]

theorem spare (g : Scale) : clearance ≤ 2*(seed g:ℤ) ∧ 2*(seed g:ℤ) ≤ headroom := by
  have bounds := seed_bounds g
  unfold clearance headroom H spanBeat
  omega

/-- Exact equality of the two choices of units. -/
theorem ticks : H = 2*(beat:ℤ) := by rw [H,spanBeat,Nat.cast_mul,Nat.cast_ofNat]

variable {i j t z : ℤ} {g : Scale} {target : ℕ} {p : Plan g target} {a : Packet}

theorem scale (lo : i ≤ j) : i*J ≤ j*J := mul_le_mul_of_nonneg_right lo positive.le

/-- All the information needed for a placement, in whole frames. -/
structure Window (a : Packet) (t z : ℤ) : Prop where
  start : a = .start ∧ t = 0 ∨ a ≠ .start ∧ clearance ≤ t
  terminal : t ≤ z+headroom
  early : Opening a = true ↔ t < 72*H
  long : 180*H ≤ z

theorem window (high : 180*beat ≤ target) (here : p.On (.event a) t) :
    Window a t p.extent := by
  obtain ⟨k,rfl,mem⟩ := here
  have long := Plan.active high mem
  obtain ⟨init,bound,cut⟩ := Plan.timing high mem
  have reach := spare g
  unfold Plan.Long at long
  constructor
  · rcases init with ⟨rfl,rfl⟩ | ⟨ne,lo⟩
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨ne,by omega⟩
  · omega
  · exact cut.trans (by unfold H; omega)
  · unfold H; omega

/-- Fires far enough in front of the gate to be a record. -/
def Active (z i : ℤ) := 0 ≤ i ∧ i+Plan.lead ≤ z

/-- The bounds do not grow with the number of records or packets. -/
def Near (i : ℤ) := -(Plan.horizon:ℤ) ≤ i ∧ i ≤ Plan.horizon

theorem nearby (time : -H ≤ i ∧ i ≤ 2*H) (limits : -66 ≤ j ∧ j ≤ 104) :
    Near (i-j*J) := by
  have low := scale limits.1
  have high := scale limits.2
  have size := order
  rw [Near,clipped]
  omega

/-- The last ordinary train and its fast responses leave a gap
at the gate. -/
theorem ordinary (live : Active z t) (lo : 0 ≤ i) (hi : i ≤ 6) :
    0 ≤ t+i*J ∧ t+i*J+H+100 ≤ z := by
  have l := scale lo
  have h := scale hi
  have clear := margins
  unfold Active at live
  omega

end Pace

end Planar.Relay
