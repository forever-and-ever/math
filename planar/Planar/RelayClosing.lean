import Planar.RelayFinance

/-!
# The unread marker and the full affine gate equation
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

/-- At the gate the marker has not yet been consumed or its
compulsory write made. -/
def threshold (m : Rig) (z : Beam) :=
  prepend m [1] ((sink m z).add (-m.dial.mask))

theorem threshold_eval (m : Rig) (z : Beam) (u : ℚ) :
    (threshold m z).eval u =
    1+m.r*(input m.dial (m.dial.device.delta+z.eval u)-m.dial.mask) := by
  rw [threshold,prepend_eval,pack,pack,add_eval,sink_eval,Int.cast_one,
    input,← Rig.r]
  simp only [sub_eq_add_neg]

theorem threshold_zero (m : Rig) :
    threshold m (fixed 0) =
      Beam.fixed (1+m.r*(input m.dial m.dial.device.delta-m.dial.mask)) := by
  refine ext_eval fun u => ?_
  rw [threshold_eval,fixed_eval,fixed_eval,add_zero]

namespace Drawing.Built

variable {B : ℕ} {c : Angles g target} {m : Rig} (h : c.drawing.Built B m)
  (p : Plan g target)
include h

theorem identity_at_end (high : 180*beat ≤ target) :
    input m.dial (p.prediction m) + Window.activations m (c.spelling p)*m.dial.mask =
      Window.bits m (c.spelling p)+m.r^(m.plate.frame*p.extent)*
        input m.dial m.dial.device.delta := by
  have bill := h.settled high p
  have checks := Ledger.clear h.clear h.small (c.caravan m p) (m.plate.frame*p.extent)
  rw [Convoy.mark] at checks
  rw [bill.digits,bill.writes,← bill.forecast,Ledger.display,input,input]
  linear_combination Ledger.periodic h.clear h.small p.extent + checks

theorem threshold_at (high : 180*beat ≤ target) :
    AtCut m c p (c.baseAt p.extent) (Beam.fixed (p.prediction m)) (threshold m (fixed 0)) := by
  intro u
  have gate := h.identity_at_end p high
  have span := h.mounted.length p (p.size high)
  let n := (Window.display (c.spelling p)).length
  have near : c.layout.cut (c.baseAt p.extent) = (n:ℤ) := by
    rw [h.mounted.finish_cut (p.size high),← span,Nat.cast_succ,add_sub_cancel_right]
  rw [Window.activations,Window.bits,Tile.extend,← Rig.r,← span,mul_one,pow_succ] at gate
  rw [threshold_zero,near,zpow_natCast,fixed_eval,fixed_eval,Gird.net,Gird.price,Gird.fees,
    c.cut_zero,zpow_zero,one_mul,one_mul,← Angles.spelling]
  unfold n
  linear_combination -gate

theorem gate (high : 180*beat ≤ target) {data y z : Beam}
    (atGate : AtCut m c p (c.baseAt p.extent) data y)
    (tail : ∀ u, data.eval u = p.prediction m + m.r^(m.plate.frame*p.extent)*z.eval u) :
    y = threshold m z := by
  refine atGate.unique ?_
  intro u
  have zero := h.threshold_at p high u
  rw [threshold_eval,fixed_eval,fixed_eval,add_zero,input,input] at zero
  have endAt : m.r^(c.layout.cut (c.baseAt p.extent))*m.r = m.r^(m.plate.frame*p.extent) := by
    rw [h.mounted.finish_cut (p.size high),zpow_sub_one₀ m.r_ne,zpow_natCast,
      mul_assoc,inv_mul_cancel₀ m.r_ne,mul_one]
  rw [threshold_eval,tail,input,input]
  linear_combination zero - m.dial.gain*z.eval u * endAt

end Drawing.Built

end

end Planar.Relay
