import Planar.RelayAcquittal

/-!
# The first terms of both error responses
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

open HeptagonalRelay Beam

namespace Drawing.Built

variable {B : ℕ} {c : Angles g target} {m : Rig} (h : c.drawing.Built B m)
include h

theorem pitch_span : m.plate.frame ≤ m.plate.pitch := by
  have frame := h.mounted.frame
  have pitch := h.mounted.pitch
  have gap := c.pitch_nontrivial
  simp only [digitAt,stride,Nat.cast_ofNat] at frame pitch
  omega

theorem twin_cost : Meter m.place 2 m.plate.twin :=
  (Meter.one.add ((Meter.scale h.small.small 7).power m.plate.echo)).relax (by norm_num)

theorem leading :
    Behind m 12 m.plate.frame (m.dial.gain-m.plate.twin) := by
  have back := (h.clear.mesh h.small).gain (Deferred.power _ h.small.small h.pitch_span)
  have line : m.dial.gain-m.plate.twin = (gear m.plate.x-1)*m.plate.twin := by
    change m.plate.twin*gear m.plate.x-m.plate.twin = _
    ring
  rw [line]
  exact Behind.deferred ((back.mul h.twin_cost).relax (by norm_num))

theorem trailing : Behind m 16 m.plate.frame (1-tooth m.plate.x/wheel m.plate.x) := by
  have mesh := h.clear.mesh h.small
  have price := mesh.base
  have cost := (((price.power 2).add (price.power 3)).add (price.power 4)).add (price.power 5)
  have line (x : ℚ) (ne : wheel x ≠ 0) :
      1-tooth x/wheel x = x*(x^2+x^3+x^4+x^5)*(wheel x)⁻¹ := by
    field_simp
    rw [wheel,tooth]
    ring
  rw [line _ mesh.wheel_ne]
  have scale : Deferred m.place 1 m.plate.frame m.plate.x :=
    Deferred.power _ h.small.small h.pitch_span
  exact Behind.deferred (((scale.mul cost).mul mesh.outer).relax (by norm_num))

theorem second :
    Behind m 32 ((m.plate.pitch:ℤ)+m.plate.frame)
      (m.dial.gain*(1+m.dial.edge)+m.plate.twin*m.plate.x) := by
  have mesh := h.clear.mesh h.small
  have eq : m.dial.gain*(1+m.dial.edge)+m.plate.twin*m.plate.x =
      m.r^(m.plate.pitch:ℤ)*((1-tooth m.plate.x/wheel m.plate.x)*m.plate.twin) := by
    change m.plate.twin*gear m.plate.x*(1+rim m.plate.x)+m.plate.twin*m.plate.x = _
    rw [mul_assoc,HeptagonalRelay.launch mesh.hub_ne,zpow_natCast]
    change _ = m.plate.x*_
    ring
  rw [eq]
  exact ((h.trailing.times h.twin_cost).shift _).relax (by norm_num)

end Drawing.Built

end

end Planar.Relay
