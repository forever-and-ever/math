import Planar.RelayDepth

/-!
# The periodic reset clears all five reserved digits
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

theorem Rig.gain_cost (m : Rig) : Meter m.place 2 m.dial.gain :=
  ⟨m.fit.gainAt.integral,(abs_of_pos (by linarith [m.fit.gain.1] : 0 < m.dial.gain)).le.trans
    m.fit.gain.2⟩

open HeptagonalRelay Beam

namespace Drawing.Built

variable {B : ℕ} {c : Angles g target} {m : Rig} (h : c.drawing.Built B m)
include h

theorem deep_base :
    Deferred m.place (c.drawing.budget+7) 26 (m.dial.base-pack m.q (arch 0) 0) := by
  have line : m.dial.base-pack m.q (arch 0) 0 =
      m.plate.bed-pack m.q (arch 0) 0 +
      (m.q^7)^m.plate.frame*(m.dial.base-m.plate.challenge-m.dial.mask)+m.plate.challenge := by
    have nz := (h.clear.periodic h.small).1
    simp only [Rig.dial,Plate.dial,Plate.base]
    field_simp
    ring
  have base : Meter m.place 1 m.dial.base :=
    ⟨m.fit.baseAt.integral,m.fit.base.trans (by norm_num)⟩
  have mask : Meter m.place 2 m.dial.mask :=
    ⟨m.fit.maskAt,(abs_of_pos m.fit.mask.1).le.trans m.fit.mask.2⟩
  have coeff := (base.sub (h.deep_challenge.total h.small.small)).sub mask
  rw [line]
  exact ((h.depth.add ((Deferred.power _ h.small.small h.deep_frame).mul coeff)).add
    h.deep_challenge).relax (by linarith)

theorem deep_gain : Deferred m.place 18 26 (m.dial.gain-1) := by
  have echo : 26 ≤ m.plate.echo := by
    have := h.mounted.echo
    have := size_digit c.echo_pos
    omega
  have mesh := h.clear.mesh h.small
  have line : m.dial.gain-1 = gear m.plate.x-1+(m.q^7)^m.plate.echo*gear m.plate.x := by
    change m.plate.twin*gear m.plate.x-1 = _
    rw [Plate.twin]
    ring
  rw [line]
  exact ((mesh.gain (Deferred.power _ h.small.small h.deep_pitch)).add
    ((Deferred.power _ h.small.small echo).mul mesh.gear_bound)).relax (by norm_num)

theorem deep_edge : Deferred m.place 2 26 (m.dial.edge-(-1)) :=
  (h.clear.mesh h.small).offset (Deferred.power _ h.small.small h.deep_pitch)

theorem deep_delta : Deferred m.place 12 26 m.dial.device.delta := by
  have d : Deferred m.place 2 1 (-m.dial.edge-1) := by
    rw [show -m.dial.edge-1 = -(m.dial.edge-(-1)) by ring]
    exact h.deep_edge.neg.lower h.small.small (by decide)
  obtain ⟨nz,bound⟩ := d.inverse h.small.small (by linarith [h.small.size])
  have cost : Meter m.place 3 (m.dial.edge-1) := by
    refine ⟨m.place.ring.sub_mem m.fit.edgeAt.integral m.place.ring.one_mem,?_⟩
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp m.fit.edge])
  have line : m.dial.device.delta =
      -((m.dial.edge-(-1))*(m.dial.edge-1)*(-m.dial.edge)⁻¹) := by
    change m.dial.edge-1/m.dial.edge = _
    have ne : m.dial.edge ≠ 0 := neg_ne_zero.mp nz
    field_simp
    ring
  rw [line]
  exact ((h.deep_edge.mul cost).mul bound).neg.relax (by norm_num)

end Drawing.Built

end

end Planar.Relay
