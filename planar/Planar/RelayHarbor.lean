import Planar.RelayCrossing

/-!
# Unrestricted panels for all three kinds of exit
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

theorem slow_tick {k : ℕ} (pos : 0 < k) :
    Deferred m.place 1 26 (m.Z^k) := by
  rw [← m.period]
  have le : m.plate.frame ≤ 2*m.plate.frame*k := by
    apply le_trans _ (Nat.le_mul_of_pos_right _ pos)
    omega
  exact Deferred.power _ h.small.small (h.deep_frame.trans le)

theorem turn_fare {d e : ℤ} (cap : (d-e).natAbs ≤ 200) (later : Bool) :
    Farewell m (Beam.turn m d e later) := by
  refine ⟨d-e,cap,?_,?_⟩
  · have eq : (Beam.turn m d e later).bias-((d-e:ℤ):ℚ) = -forecast m.clock later := by
      simp only [Beam.turn,Int.cast_sub]
      ring
    rw [eq,forecast]
    split
    · exact (h.slow_tick (k := beat) (by decide)).neg.relax (by norm_num)
    · exact ⟨0,Meter.zero.relax (by norm_num),by ring⟩
  · simpa only [pow_one,Beam.turn] using h.slow_tick (by decide : 0 < 1)

theorem final_fare : Farewell m (last m) := by
  refine ⟨2,by decide,?_,?_⟩
  · have eq : (last m).bias-((2:ℤ):ℚ) = -(m.dial.edge-(-1)) := by
      rw [last]; push_cast; ring
    rw [eq]
    exact h.deep_edge.neg
  · have cost := h.deep_frame
    have eq : (last m).rate = m.r^m.plate.frame := by
      change m.Z/m.r^m.plate.frame = _
      rw [Rig.Z,m.tick.period,two_mul,pow_add,mul_div_cancel_right₀ _ (pow_ne_zero _ m.r_ne)]
    rw [eq]
    exact Deferred.power _ h.small.small cost

theorem seed_fare : Farewell m (Beam.fixed (-m.Z^(seed g))) := by
  refine ⟨0,by decide,?_,0,Meter.zero.relax (by norm_num),by simp [Beam.fixed]⟩
  simp only [Beam.fixed,Int.cast_zero,sub_zero]
  exact (h.slow_tick (k := seed g) (by unfold seed; exact Nat.add_pos_left (by decide : 0 < beat) _)).neg.relax (by norm_num)

end Drawing.Built

namespace Drawing.Built

variable {c : Angles g target} {m : Rig} (h : c.drawing.Built c.allowance m)
include h

theorem harbor (high : 180*beat ≤ target) {p : Plan g target}
    {data y z : Beam} {leave gate : Beam → Prop}
    (atGate : AtCut m c p (c.baseAt p.extent) data y)
    (tail : ∀ u, data.eval u = p.prediction m + m.r^(m.plate.frame*p.extent)*z.eval u)
    (fare : Farewell m z) (here : gate z) :
    Shield m leave gate (c.baseAt p.extent) y := by
  rw [h.gate p high atGate tail]
  exact h.sealed_gate fare here

end Drawing.Built

end

end Planar.Relay
