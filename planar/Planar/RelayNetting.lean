import Planar.RelaySundry

/-!
# Signal and challenge contributions apart from the markers
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

open MatrixMortality.HeptagonalRelay

namespace Convoy

/-- Remove the markers, which are billed as a shift of all activations. -/
def net (m : Rig) (v : Convoy) :=
  residue m v - cost m v * m.r^m.plate.lag * m.r⁻¹

theorem net_event (m : Rig) (t : ℤ) (a : Packet) :
    net m (.event t a) = m.r^t *
      (m.plate.twin * excess m a .signal - m.plate.challenge *
        (advance m * excess m a .before + excess m a .after)) := by
  rw [net,residue,cost,elevated]
  ring

theorem net_train (m : Rig) (t : ℤ) :
    net m (.train t) = m.r^t *
      (m.plate.twin * value m.plate.x N -
        m.plate.challenge * ((advance m - 1)*wheel m.plate.x)) := by
  rw [net,residue,cost,elevated,show ones [0,1,2,3,4,5,6] = D from rfl,
    MatrixMortality.HeptagonalRelay.train,mark]
  ring

theorem net_cost (m : Rig) (l : List Convoy) :
    (l.map (net m)).sum + (l.map (cost m)).sum * m.r^m.plate.lag * m.r⁻¹ =
      (l.map (residue m)).sum := by
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,
      List.sum_cons,net,← ih]
    ring

end Convoy

namespace Plan

/-- Sum of the packet residues on one track, before the optional
one-beat advance for the first challenge. -/
def revenue (p : Plan g target) (m : Rig) (s : Packet.Track) :=
  (p.cues.map fun e => m.r^(m.plate.frame*e.1) * Convoy.excess m e.2 s).sum

theorem return_packets (p : Plan g target) (m : Rig) :
    ((p.cues.map (send m)).map (Convoy.net m)).sum =
      m.plate.twin*p.revenue m .signal -
        m.plate.challenge*(Convoy.advance m*p.revenue m .before + p.revenue m .after) := by
  simp only [revenue,List.map_map,Function.comp_def,send,Convoy.net_event,zpow_natCast]
  induction p.cues with
  | nil => simp
  | cons v l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    ring

end Plan

namespace Mounted

variable {m : Rig} {c : Angles g target} (a : Mounted c m) (p : Plan g target)
include a

theorem item (u : Stripe) (s : Packet.Track) :
    Weigh m.block (c.layer (.track u .main)
      (fun i t => p.stash s i t - p.earn s i t))
      (m.block^(c.stripe u)*((if s = .before then Convoy.advance m else 1)*p.revenue m s)) := by
  have paid := c.excess (.track u .main) p m.block_ne s
  rw [Plan.revenue,← List.sum_map_mul_left,← List.sum_map_mul_left]
  have eq (e : Cue) :
      m.block^(c.atCell (.track u .main) 0 (e.1-Pace.jump s)) *
        (e.2.stored s (m.block^c.pitch) - e.2.pay s (m.block^c.pitch)) =
      m.block^(c.stripe u)*((if s = .before then Convoy.advance m else 1) *
        (m.r^(m.plate.frame*e.1)*Convoy.excess m e.2 s)) := by
    rw [a.horizontal,Pace.jump,Convoy.excess]
    split
    · rw [a.advanced]; ring
    · rw [sub_zero,a.at_main]; ring
  simp only [eq] at paid
  exact paid

end Mounted

end

end Planar.Relay
