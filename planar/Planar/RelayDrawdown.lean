import Planar.RelaySolvency

/-!
# Connecting an arbitrary row to the exact affine reader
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

/-- The disagreement with the legal plan after charging the error
digits. The free coefficient does not contribute to those digits. -/
structure Covered (m : Rig) (c : Angles g target) (p : Plan g target) (l w : ℕ)
    (data : Beam) (e : ℤ → ℤ) : Prop where
  drift : Behind m 1000000 (c.layout.cut (l+w:ℕ))
    (m.dial.gain*(p.prediction m-data.bias) - Angles.errors m e l w)
  tail : Behind m 100000 (c.layout.cut (l+w:ℕ)) data.rate

namespace Drawing.Built

variable {c : Angles g target} {m : Rig} (h : c.drawing.Built c.allowance m)
include h

variable {n l d : ℕ} {data y : Beam} {p : Plan g target} {e : ℤ → ℤ}

theorem payable (high : 180*beat ≤ target) (s : c.Section p n l d)
    (read : AtCut m c p l data y) (small : c.ErrorAt e)
    (pay : Covered m c p l (d+1) data e)
    (x : Grid g target) (prop : c.Propose p n l (l+(d+1)) x) :
    ∃ t, Paid m t ∧ Angles.reading m c p e l d y x t := by
  have le := s.last.trans (c.base_mono s.before)
  obtain ⟨b,cost,bias⟩ := pay.drift.add (h.residue_bound s prop)
  obtain ⟨a,price,rate⟩ := pay.tail.times m.gain_cost.neg
  refine ⟨⟨(c.nest p m (l+(d+1))).bias+b,a⟩,⟨?_,?_⟩,(read.measured _).mpr ?_⟩
  · exact ((h.solvent p high le).add cost).relax h.margins
  · exact price.relax ((by norm_num : (100000:ℚ)*2 ≤ 1000000).trans h.rates)
  intro u
  have honest := h.nested p high le u
  rw [Gird.net_add,zero_add,Beam.fixed_eval,input,eval,c.remain_rate] at honest
  rw [h.provisional s high prop.safe small,input,eval,eval]
  linear_combination honest - bias - u*rate

theorem guarded {leave gate : Beam → Prop} (high : 180*beat ≤ target)
    (s : c.Section p n l d) (read : AtCut m c p l data y)
    (small : c.ErrorAt e) (pay : Covered m c p l (d+1) data e)
    (advance : ∀ x t, c.Propose p n l (l+(d+1)) x → Angles.reading m c p e l d y x t →
      Window.Pass (c.layout.row (c.draft p x e) l (d+1)) →
      Panel m leave gate false (fringe m t)) :
    Shield m leave gate l y :=
  s.shield high h.ready h.spare small (h.payable high s read small pay) advance

end Drawing.Built

end

end Planar.Relay
