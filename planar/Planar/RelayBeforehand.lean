import Planar.RelayTally

/-!
# Bounds for the two exceptional plans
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

namespace Rig

variable (m : Rig) {n : ℕ}

theorem finish_cost (target : ℕ) :
    Behind m 3 (m.plate.frame*(2*target+1):ℕ)
      (m.r^(2*m.plate.frame*target+m.plate.frame)*(1-m.dial.edge)) := by
  rw [show 2*m.plate.frame*target+m.plate.frame=m.plate.frame*(2*target+1) by ring]
  exact ((m.waits (le_refl (2*target+1))).times m.end_cost).relax (by norm_num)

theorem entry_cost (g : Scale) :
    Behind m 1 (m.plate.frame*(200*spanBeat):ℕ) (m.Z^(200*beat+seed g)) :=
  m.ticks (by unfold spanBeat; omega)

end Rig

namespace Plan

variable {p : Plan g target} (m : Rig) {n : ℕ}

theorem finish_tail (target : ℕ) (ok : n ≤ 2*target) :
    Behind m 4 (m.plate.frame*n:ℕ) ((finish : Plan g target).prediction m) :=
  ((m.ticks ok).neg.sub (slip (m.finish_cost target) (by omega : n ≤ 2*target+1))).relax
    (by norm_num)

theorem no_entry (high : 180*beat ≤ target) (wrong : p ≠ .launch) :
    Behind m 4 (m.plate.frame*spanBeat:ℕ) (p.prediction m) := by
  cases p with
  | launch => exact (wrong rfl).elim
  | line r v => exact (v.opening_bound m high).relax (by norm_num)
  | finish => exact finish_tail m _ (by unfold spanBeat; omega)

theorem through (p : Plan g target) (high : 180*beat ≤ target)
    (early : (n:ℤ) ≤ Pace.J) : n < p.extent := by
  have floor := p.floor high
  have := Pace.order
  unfold Pace.H at this
  omega

end Plan

namespace Drawing.Built

variable {B : ℕ} {c : Angles g target} {m : Rig} (h : c.drawing.Built B m)
include h

theorem late_entry {n : ℕ} (le : (n:ℤ) ≤ Pace.J) :
    Behind m 2 (m.plate.frame*n:ℕ) (1+m.dial.edge) := by
  have bound := (h.clear.mesh h.small).offset (Deferred.power _ h.small.small
    (le_refl m.plate.pitch))
  have cost : Behind m 2 m.plate.pitch (m.dial.edge-(-1)) := Behind.deferred bound
  rw [sub_neg_eq_add,add_comm] at cost
  exact cost.early (h.pitch_after le)

end Drawing.Built

end

end Planar.Relay
