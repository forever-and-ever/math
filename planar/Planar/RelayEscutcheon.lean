import Planar.RelayBooth

/-!
# Entering a protected interval from a preceding spacer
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

/-- Strict advancement; if a spacer precedes the interval then
its right edge is certified as well. -/
structure Shield (m : Rig) (leave gate : Beam → Prop) (l : ℕ) (b : Beam) : Prop where
  panel : Panel m leave gate true b
  edge : 0 < l → EdgeBack m b

variable {m : Rig} {leave gate : Beam → Prop} {b : Beam} {l : ℕ}

theorem Panel.weak (p : Panel m leave gate true b) : Panel m leave gate false b := by
  cases p with
  | ones h t => exact .ones h t
  | field c h t => exact .field c h t
  | pair c h t => exact .pair c h t
  | choose h t f => exact .choose h t f
  | start c h t => exact .start c h t
  | frame c h t => exact .frame c h t
  | endAt c h d e => exact .endAt c h d e

theorem Shield.fringe {strict : Bool} (h : Shield m leave gate l b) (pos : 0 < l) :
    Panel m leave gate strict (fringe m b) := Panel.ones (k := 4) (h.edge pos) h.panel.weak

namespace Angles.Section

variable {c : Angles g target} {p : Plan g target} {n d : ℕ}
  {e : ℤ → ℤ} {start : Beam} (s : c.Section p n l d)
include s

theorem outer (high : 180*beat ≤ target) (space : Room m)
    (budget : 4*(202+2*Fintype.card (Jet g target)) ≤ m.radius)
    (small : c.ErrorAt e) (pos : 0 < l) {t : Beam}
    (paid : Paid m t) (atBeam : reading m c p e l d start p.grid t) :
    EdgeBack m start := by
  have eq := (c.layout.strip_full (c.draft p p.grid e) l d m t).trans atBeam
  have bound := s.bounds high space budget small (c.propose p n l _) paid
  obtain ⟨tail,line⟩ := c.layout.tip_tail (c.draft p p.grid e) l d
  rw [line] at eq bound
  let w := c.layout.tip (c.draft p p.grid e) l d
  have inside : w.1.Interior := by
    have inner := Tile.inner (c.layout l) (c.draft p p.grid e l)
      (mt (c.layout_head l).mp (by omega))
    cases d <;> exact inner
  rw [← eq]
  exact (bound.width _ List.mem_cons_self).edge space inside (bound.tail.bill space) _

theorem shield (high : 180*beat ≤ target) (space : Room m)
    (budget : 4*(202+2*Fintype.card (Jet g target)) ≤ m.radius) (small : c.ErrorAt e)
    (pay : ∀ x, c.Propose p n l (l+(d+1)) x →
       ∃ t, Paid m t ∧ reading m c p e l d start x t)
    (advance : ∀ x t, c.Propose p n l (l+(d+1)) x → reading m c p e l d start x t →
      Window.Pass (c.layout.row (c.draft p x e) l (d+1)) →
      Panel m leave gate false (fringe m t)) :
    Shield m leave gate l start := by
  obtain ⟨t,paid,atBeam⟩ := pay _ (c.propose p n l _)
  exact ⟨s.panel high space budget small pay advance,
    fun pos => s.outer high space budget small pos paid atBeam⟩

end Angles.Section

end

end Planar.Relay
