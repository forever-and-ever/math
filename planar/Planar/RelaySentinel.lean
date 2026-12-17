import Planar.RelayStride

/-!
# Unrestricted patrol before finite compression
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

theorem guards (high : 180*beat ≤ target) : Guards m g target (c.sentry m) where
  start := .inl ⟨rfl,rfl,rfl⟩
  slopes := h.mounted.slopes
  launch := h.launch_panel high
  step := by
    intro s n x here d small
    rcases here with ⟨rfl,rfl,rfl⟩|⟨p,i,y,_,seat,read,rfl⟩
    · let p : Plan g target := .finish
      have start := Standing.start high p
      have eq := AtCut.initial m c p (p.tried m 0 d)
      have first := h.stride high start small (l := 0) le_rfl (Nat.zero_le _) eq
      rw [Plan.tried_zero] at first
      exact first.panel
    · have cut := read.apply ⟨m.Z*d,m.Z*m.Z⟩
      rw [← Plan.tried_eq] at cut
      have next := h.stride high seat small (c.ordered _).1.le le_rfl cut
      rw [Beam.before,← fringe_apply]
      exact next.fringe (by have := c.ordered (2*i); omega)

end Drawing.Built

end

end Planar.Relay
