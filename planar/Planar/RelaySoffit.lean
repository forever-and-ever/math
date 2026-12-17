import Planar.RelayLintel

/-!
# Isolating the signed digit at a gate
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

open Beam

/-- A small signed digit followed by a tail outside the guard. -/
def Farewell (m : Rig) (z : Beam) :=
  ∃ k : ℤ, k.natAbs ≤ 200 ∧ Deferred m.place 2 26 (z.bias-k) ∧
    Deferred m.place 1 26 z.rate

theorem Farewell.zero (m : Rig) : Farewell m (fixed 0) := by
  refine ⟨0,by decide,⟨0,Meter.zero.relax (by norm_num),?_⟩,0,Meter.zero.relax (by norm_num),?_⟩
  all_goals simp [Beam.fixed]

theorem arch_price (m : Rig) (k : ℤ) :
    pack m.q (arch (-k)) 0 = pack m.q (arch 0) 0 - k := by
  simp only [arch,filled,List.cons_append]
  conv_lhs => rw [pack,Int.cast_neg]
  conv_rhs => rw [pack,Int.cast_zero]
  ring

namespace Drawing.Built

variable {B : ℕ} {c : Angles g target} {m : Rig} (h : c.drawing.Built B m)
include h

theorem sink_cost {z : Beam} {k : ℤ} (size : k.natAbs ≤ 200)
    (bias : Deferred m.place 2 26 (z.bias-k)) :
    Deferred m.place (c.drawing.budget+4000) 26 ((sink m z).bias-pack m.q (arch (-k)) 0) := by
  have digit : Meter m.place 200 k := ⟨m.place.cast _,by exact_mod_cast int_cap size⟩
  have eq : (sink m z).bias-pack m.q (arch (-k)) 0 =
      m.dial.base-pack m.q (arch 0) 0 -
        (m.dial.device.delta+(z.bias-k))*m.dial.gain - (m.dial.gain-1)*k := by
    rw [arch_price,Beam.sink,Beam.apply,Beam.source,Beam.eval,Beam.add]
    ring
  rw [eq]
  exact ((h.deep_base.sub ((h.deep_delta.add bias).mul m.gain_cost)).sub
    (h.deep_gain.mul digit)).relax (by linarith)

end Drawing.Built

namespace Drawing.Built

variable {c : Angles g target} {m : Rig} (h : c.drawing.Built c.allowance m)
include h

theorem emerge {z : Beam} (fare : Farewell m z) :
    ∃ (d : ℤ) (y : Beam), Fits m d ∧ Paid m y ∧
      sink m z = prepend m (filled (d+1)) (spacer m 0 y) := by
  obtain ⟨k,cap,bias,rate⟩ := fare
  obtain ⟨b,mb,line⟩ := h.sink_cost cap bias
  have slope : Deferred m.place 2 26 (sink m z).rate := by
    change Deferred _ _ _ (-m.dial.gain*z.rate)
    rw [mul_comm]
    exact (rate.mul m.gain_cost.neg).relax (by norm_num)
  obtain ⟨a,ma,speed⟩ := slope
  refine ⟨-k-1,⟨b,a⟩,?_,⟨mb.relax ?_,ma.relax ?_⟩,?_⟩
  · have := h.large
    unfold Fits
    omega
  · linarith [h.cap,Nat.cast_nonneg (α := ℚ) c.drawing.budget]
  · exact le_trans (by norm_num) h.rates
  · rw [sub_add_cancel,spacer,← prepend_append,show filled (-k) ++
      List.replicate (0+5) 1 = arch (-k) from rfl]
    have eq : (sink m z).bias = pack m.q (arch (-k)) b := by
      have packEq := HeptagonalRelay.Plate.Ready.pack_shift m.q 0 b (arch (-k))
      rw [zero_add,arch_length] at packEq
      rw [packEq,← line]
      ring
    exact ext_eval fun u => by rw [eval,prepend,eval,eq,speed,arch_length]

end Drawing.Built

end

end Planar.Relay
