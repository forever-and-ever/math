import Planar.RelayHammer

/-!
# A physical spelling for every legal phrase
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

theorem Plan.size (p : Plan g target) (high : 180*beat ≤ target) : 0 < p.extent := by
  have h := p.floor high
  have pos := Shuttle.Scale.beat_pos
  unfold spanBeat at h
  omega

namespace Drawing.Built

variable {m : Rig} {c : Angles g target} {B : ℕ} (h : c.drawing.Built B m)
include h

theorem settled (high : 180*beat ≤ target) (p : Plan g target) :
    Ledger.Settled m (c.spelling p) (c.caravan m p) p.extent (p.prediction m) :=
  ⟨h.mounted.length p (p.size high),c.sizes p h.ready high,c.passing p high,c.forecast m p,
    h.mounted.activations p high (p.size high),
    h.mounted.printed p high (p.size high) h.background h.quick⟩

theorem paid (high : 180*beat ≤ target) : Plan.Paid m g target :=
  fun p => Ledger.payment h.clear h.small (h.settled high p)

theorem casting (high : 180*beat ≤ target) : Casting m g target :=
  Plan.casting (h.paid high) (by have := Shuttle.Scale.beat_pos; omega)

theorem funded (high : 180*beat ≤ target) : ∃ l, Funding m g target l :=
  (h.casting high).table

end Drawing.Built

/-- No upper bound on the length of the incoming word, and no
additional restriction on the requested numerical allowance. -/
theorem funded (g : Scale) (target B : ℕ) (high : 180*beat ≤ target) :
    ∃ (c : Angles g target) (m : Rig), c.drawing.Built B m ∧ ∃ l, Funding m g target l := by
  obtain ⟨c⟩ := angles g target
  obtain ⟨m,h⟩ := c.drawing.build B
  exact ⟨c,m,h,h.funded high⟩

end

end Planar.Relay
