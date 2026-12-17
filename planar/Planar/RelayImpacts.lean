import Planar.RelayRestrict

/-!
# All short deliveries and markers stop at the gate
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

variable (c : Angles g target) {p : Plan g target} {z : ℤ}

/-- An output digit, as opposed to a marker one digit before its centre. -/
def Within (p : Plan g target) (z : ℤ) := 0 < z ∧ z < c.baseAt p.extent

theorem lag_pos : 0 < c.lag := by have := c.enough; omega

theorem short (high : 180*beat ≤ target) (hit : c.fire p.grid z ≠ 0) :
    c.Within p z := by
  have paid := c.fire_bound high hit
  have := c.lag_pos
  exact ⟨paid.1,by omega⟩

theorem ends (high : 180*beat ≤ target) (hit : c.lay p.flag z ≠ 0) :
    0 < z ∧ z ≤ c.baseAt p.extent := by
  rw [c.markers] at hit
  have paid := c.fire_bound high hit
  have := c.lag_pos
  omega

theorem fast_stop (high : 180*beat ≤ target) (j : Jet g target)
    (hit : c.fire p.grid (z-c.tap j) ≠ 0) : c.Within p z := by
  have paid := c.fire_bound high hit
  have rate := c.bounds j
  rw [Within]
  omega

theorem splash_stop (high : 180*beat ≤ target) (hit : c.lay p.grid.splash z ≠ 0) :
    c.Within p z := by
  rw [c.splash_eq p.switched] at hit
  obtain ⟨j,_,nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hit
  exact c.fast_stop high (.inr j) (right_ne_zero_of_mul nz)

theorem tracks_inside (u : Stripe) {i : ℤ} (hi : Narrow i) {t : ℤ}
    (fromLeft : 1 ≤ t) (fromRight : t+1 ≤ p.extent) :
    c.Within p (c.atCell (.track u .main) i t) := by
  have range := c.tracks u hi
  have left := mul_le_mul_of_nonneg_right fromLeft c.width_pos.le
  have right := mul_le_mul_of_nonneg_right fromRight c.width_pos.le
  rw [add_mul] at right
  rw [Within,base_cast,atCell,time]
  omega

theorem stores (high : 180*beat ≤ target) (u : Stripe) {s : Packet.Track} {i t : ℤ}
    (lit : p.stash s i t ≠ 0) : c.Within p (c.atCell (.track u .main) i t) := by
  obtain ⟨range,lo,hi⟩ := p.stash_range lit high
  exact c.tracks_inside u (by unfold Narrow; omega) lo (by omega)

theorem late_signal (high : 180*beat ≤ target) (u : Stripe) {i t : ℤ}
    (lit : p.debit i t ≠ 0) : c.Within p (c.atCell (.track u .main) i t) := by
  have endAt : i = -1 ∧ t = p.extent-Pace.J :=
    of_not_not fun n => lit (lamp.dark n)
  have gap := Pace.order
  have bound : Pace.H ≤ p.extent := Int.ofNat_le.mpr (p.floor high)
  exact c.tracks_inside u (by unfold Narrow; omega) (by omega) (by omega)

theorem spare (u : Stripe) {i t : ℤ}
    (lit : p.spill i t ≠ 0) : c.Within p (c.atCell (.track u .main) i t) := by
  have active : (i = -7 ∧ Trigger.On p .close (t-i*Pace.J)) ∨
      (i = 7 ∧ Trigger.On p .wake (t-i*Pace.J)) := by
    by_contra no
    obtain ⟨a,b⟩ := not_or.mp no
    exact lit (by rw [Plan.spill,lamp.dark a,lamp.dark b,sub_self])
  have rates := Pace.order
  have width : p.Long → 180*Pace.H ≤ p.extent := by
    intro h
    unfold Plan.Long at h
    rw [Pace.H]
    omega
  rcases active with ⟨rfl,h⟩|⟨rfl,h⟩
  · obtain ⟨long,eq⟩ := Trigger.close_iff.mp h
    have := width long
    rw [Trigger.EndPin] at eq
    exact c.tracks_inside u (by unfold Narrow; decide) (by omega) (by omega)
  · obtain ⟨long,eq⟩ := Trigger.wake_iff.mp h
    have := width long
    exact c.tracks_inside u (by unfold Narrow; decide) (by omega) (by omega)

end Angles

end

end Planar.Relay
