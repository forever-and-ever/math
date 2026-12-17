import Planar.RelayImpacts

/-!
# The highest train responses also precede the gate
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

namespace Angles

variable (c : Angles g target) {p : Plan g target} {s : Slot g target} {i t : ℤ}

theorem last_marker (high : 180*beat ≤ target) (hit : p.grid (some s) i t ≠ 0) :
    0 < c.socket (some s) i t ∧
      c.socket (some s) i t + c.lag + c.width < c.baseAt p.extent := by
  obtain ⟨lo,_,endSite|space⟩ := Plan.range high hit
  · exact (nomatch endSite.1)
  have inside := c.in_frame (p.switched.openSite hit) t
  have late := mul_le_mul_of_nonneg_right space c.width_pos.le
  have size := c.size
  have width := c.width_pos
  have pin := c.pins
  have start := mul_nonneg lo width.le
  rw [add_mul,add_mul] at late
  rw [add_mul,one_mul] at inside
  rw [lag,base_cast]
  omega

theorem streak_stop (high : 180*beat ≤ target) (b : Bool) (hi : Narrow i)
    (lit : p.streak s i t ≠ 0) :
    c.Within p (c.atCell (.track (.challenge b) (.high s)) i t) := by
  by_cases off : p.grid (some s) i t = 0
  · have hit : p.grid (some s) i (t-Pace.H) ≠ 0 :=
      fun zero => lit (by rw [Plan.streak,off,zero,sub_zero])
    have safe := c.last_marker high hit
    have before := c.rails (.challenge b)
    have unit := c.size
    have scale : c.width = 1000000*c.unit := rfl
    have n := c.lag_pos
    have eq : c.atCell (.track (.challenge b) (.high s)) i t =
        c.socket (some s) i (t-Pace.H) + c.lag + c.stripe (.challenge b) := by
      rw [atCell,c.high,socket,atCell,button,lag,time,time]
      ring
    rw [eq,Within]
    omega
  · have fire : c.fire p.grid (c.socket (some s) i t) ≠ 0 := by
      rwa [c.fire_eq _ _ hi]
    have place : c.atCell (.track (.challenge b) (.high s)) i t =
        c.socket (some s) i t + c.tap (.inl b) := by
      rw [atCell,c.high,socket,atCell,button,tap,prompt,query,time,time]
      ring
    exact c.fast_stop high (.inl b) (by rwa [place,add_sub_cancel_right])

theorem chirp_stop (high : 180*beat ≤ target) (b : Bool)
    (lit : p.chirp s i t ≠ 0) :
    c.Within p (c.atCell (.track (.signal b) (.high s)) i t) := by
  let u := t-Pace.H-i*Pace.J
  have band := ((trainCoeff_range i).resolve_right (left_ne_zero_of_mul lit)).2
  have on : p.Sends s.1.driver u := of_not_not fun off =>
    right_ne_zero_of_mul lit (lamp.dark off)
  have front : p.grid (some s) 0 u ≠ 0 := by
    rw [Plan.grid,ne_eq,lamp.zero,not_not,Plan.train,zero_mul,sub_zero]
    exact ⟨le_rfl,by decide,on⟩
  have last : p.grid (some s) 6 (u+6*Pace.J) ≠ 0 := by
    rw [Plan.grid,ne_eq,lamp.zero,not_not,Plan.train,add_sub_cancel_right]
    exact ⟨by decide,le_rfl,on⟩
  have first := c.last_marker high front
  have back := c.last_marker high last
  have gap := c.enough
  have lo := mul_le_mul_of_nonneg_right band.1 gap.1.le
  have hi := mul_le_mul_of_nonneg_right band.2 gap.1.le
  have signal := c.rails (.signal b)
  have width : c.width = 1000000*c.unit := rfl
  have sz := c.size
  have eq : c.atCell (.track (.signal b) (.high s)) i t =
      c.socket (some s) 0 u + c.lag + i*c.pitch + c.stripe (.signal b) := by
    unfold u
    rw [atCell,c.high,socket,atCell,button,lag,pitch,time,time,time]
    ring
  have lastAt : c.socket (some s) 6 (u+6*Pace.J) = c.socket (some s) 0 u + 6*c.pitch := by
    rw [socket,socket,atCell,atCell,button,button,pitch,time,time,time]
    ring
  rw [lastAt] at back
  rw [eq,Within]
  omega

end Angles

end

end Planar.Relay
