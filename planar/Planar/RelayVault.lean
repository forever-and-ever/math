import Planar.RelayTails

/-!
# Every high term starts beyond the following cut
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

open HeptagonalRelay

namespace Mounted

variable {m : Rig} {c : Angles g target} (a : Mounted c m)
include a

theorem headroom : m.plate.frame+25 ≤ m.plate.lag-m.plate.pitch := by
  have rank := Pace.order
  have space := mul_le_mul_of_nonneg_right (show Pace.J+100 ≤ Pace.H by omega) c.width_pos.le
  have step := c.offset_bounds
  have unit := c.size
  have bound := c.pins
  have full : c.width = 1000000*c.unit := rfl
  have delay : c.pitch+c.width+1 ≤ c.lag := by
    rw [add_mul] at space
    rw [Angles.pitch,Angles.time,Angles.lag]
    omega
  have frame := a.frame
  have pitch := a.pitch
  have lag := a.lag
  simp only [digitAt,stride,Nat.cast_ofNat] at frame pitch lag
  omega

theorem period : 25 ≤ m.plate.frame := by
  have wide := size_digit c.width_pos
  have frame := a.frame
  omega

end Mounted

namespace Drawing.Built

variable {m : Rig} {c : Angles g target} {B : ℕ} (h : c.drawing.Built B m)
include h

theorem high_cost :
    Behind m 27 m.plate.frame (m.dial.mask-m.plate.taps) := by
  have mesh := h.clear.mesh h.small
  have tracks : Meter m.place 2 m.plate.twin :=
    (Meter.one.add ((Meter.scale h.small.small 7).power m.plate.echo)).relax (by norm_num)
  have coeff : Meter m.place 24 (m.plate.twin*blade m.plate.x/wheel m.plate.x) := by
    rw [div_eq_mul_inv]
    exact ((tracks.mul mesh.blade_bound).mul mesh.outer).relax (by norm_num)
  have gap := h.mounted.headroom
  have marker := (Behind.power m (m.plate.lag-1)).early
    (j := (m.plate.frame:ℤ)) (by omega)
  have challenge := (h.clear.challenges h.small).total h.small.small
  have pair := ((Behind.power m m.plate.lag).times challenge).early
    (j := (m.plate.frame:ℤ)) (by omega)
  have signal := ((Behind.power m (m.plate.lag-m.plate.pitch)).times coeff).early
    (j := (m.plate.frame:ℤ)) (by omega)
  have eq : m.dial.mask-m.plate.taps = m.r^(m.plate.lag-1) +
      m.r^m.plate.lag*m.plate.challenge +
      m.r^(m.plate.lag-m.plate.pitch)*(m.plate.twin*blade m.plate.x/wheel m.plate.x) := by
    change m.plate.mask - _ = _
    rw [Plate.mask,Rig.r]
    abel
  rw [eq]
  exact ((marker.add pair).add signal).relax (by norm_num)

omit h in
theorem left_in_frame {p : Plan g target} {n l d : ℕ} (s : c.Section p n l d) :
    d+1 ≤ c.width.toNat := by
  have start := s.first
  have stop := s.last
  rw [Angles.baseAt,Nat.mul_succ,← Angles.baseAt] at stop
  omega

theorem high_sum {p : Plan g target} {x : Grid g target} {n l d : ℕ}
    (s : c.Section p n l d) (safe : Switched x) :
    Behind m ((c.width:ℚ)*27) (c.layout.cut (l+(d+1):ℕ))
      (portion m.block (c.change p x) l (d+1) * (m.dial.mask-m.plate.taps)) := by
  rw [mul_comm _ (m.dial.mask-m.plate.taps),← portion.scale]
  refine Behind.relax (Behind.collect _ _ (B := 27*1) ?_) ?_
  · intro i left _
    have gap : (↑(l+(d+1):ℕ):ℤ) ≤ i+c.width := by
      have bound := left_in_frame s
      have up := c.width_cast
      omega
    have le : c.layout.cut (l+(d+1):ℕ) ≤ digitAt i + (m.plate.frame:ℤ) := by
      have wide := mul_le_mul_of_nonneg_left gap (show (0:ℤ) ≤ stride by simp)
      rw [Gird.cut,h.mounted.frame]
      unfold digitAt
      rw [mul_add] at wide
      omega
    exact ((h.high_cost.times (c.change_small p x m safe i)).shift_cell i).early le
  · have cap : ((d+1:ℕ):ℚ) ≤ (c.width:ℚ) := by
      have le := left_in_frame s
      have z := c.width_cast
      exact_mod_cast (show ((d+1:ℕ):ℤ) ≤ c.width by omega)
    linarith

end Drawing.Built

end

end Planar.Relay
