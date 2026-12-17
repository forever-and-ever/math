import Planar.RelayLatency

/-!
# Reading a digit and the possible launch discrepancy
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

variable {c : Angles g target} {m : Rig} (h : c.drawing.Built c.allowance m)
include h

variable {n : ℕ} {data y : Beam} {p : Plan g target} {leave gate : Beam → Prop}
  {a b : ℤ}

theorem covered (ok : Aligned m n p data a b)
    (w : ℕ) (endAt : c.baseAt n+w = c.port n) :
    Covered m c p (c.baseAt n) w data (c.flaw n a b) := by
  have cover := (endAt ▸ h.mounted.port_bound n :
    c.layout.cut (c.baseAt n+w:ℕ) ≤ (m.plate.frame*(n+1):ℕ))
  refine ⟨?_,ok.rate.early cover⟩
  rw [h.mounted.difference endAt]
  have value := (((ok.drift.times m.gain_cost).add (h.comparing (n := n) ok.digit)).sub
    (h.opening ok.entry ok.phase)).early cover
  convert value.relax (by norm_num : (100000:ℚ)*2+2400+32 ≤ 1000000) using 1
  ring

theorem scrutiny (high : 180*beat ≤ target) (before : n < p.extent)
    (read : AtCut m c p (c.baseAt n) data y) (ok : Aligned m n p data a b)
    (next : a = 0 → b = 0 → Postponed m (n+1) p data → ∀ t,
      AtCut m c p (c.port n) data t → Panel m leave gate false (fringe m t)) :
    Shield m leave gate (c.baseAt n) y := by
  refine h.inspect high before read ok (h.covered ok) ?_
  rintro rfl rfl
  exact next rfl rfl ok.exact

theorem traverse (high : 180*beat ≤ target) (before : n < p.extent)
    (read : AtCut m c p (c.baseAt n) data y) (ok : Aligned m n p data a b)
    (next : a = 0 → b = 0 → ∀ q : Plan g target, Grid.Retains p q n → ∀ t,
      AtCut m c q (c.baseAt (n+1)) data t → Shield m leave gate (c.baseAt (n+1)) t) :
    Shield m leave gate (c.baseAt n) y := by
  refine h.scrutiny high before read ok ?_
  intro eq eq' late t cut
  exact (h.crossing high before (c.ordered n).1.le le_rfl cut late (next eq eq')).fringe
    (by have := c.ordered n; omega)

end Drawing.Built

end

end Planar.Relay
