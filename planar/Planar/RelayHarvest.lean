import Planar.RelayMarches

/-!
# Aggregating the packets and ordinary trains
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

namespace Angles

variable (c : Angles g target) {R : ℚ} (a : Aisle g target) (p : Plan g target)

theorem cost_row {α : Type} (l : List α) (f : α → Fabric) (b : α → ℚ)
    (h : ∀ k, Weigh R (c.layer a (f k)) (b k)) :
    Weigh R (c.layer a fun i t => (l.map fun k => f k i t).sum) (l.map b).sum := by
  rw [funext (c.layer_list a f l)]
  exact Weigh.list (a := fun k => c.layer a (f k)) fun k _ => h k

theorem packets (nz : R ≠ 0) (d : ℤ) (f : Packet → ℤ → ℤ) (v : Packet → ℚ)
    (h : ∀ k, Freight (R^c.pitch) (f k) (v k)) :
    Weigh R (c.layer a (p.scatter d f))
      (p.cues.map fun e => R^(c.atCell a 0 (e.1-d)) * v e.2).sum := by
  have table : p.scatter d f =
      fun i t => (p.cues.map fun e => runout (f e.2) (e.1-d) i t).sum :=
    funext fun i => funext fun t => p.scatter_eq d f i t
  rw [table]
  exact c.cost_row a p.cues (fun e => runout (f e.2) (e.1-d)) _
    (fun e => c.layer_price a nz (h e.2) _)

theorem trains (nz : R ≠ 0) (s : Slot g target) (d : ℤ) {f : ℤ → ℤ} {v : ℚ}
    (h : Freight (R^c.pitch) f v) :
    Weigh R (c.layer a (p.relayAt s d f))
      ((p.starts s).map fun u => R^(c.atCell a 0 (u+d)) * v).sum := by
  rw [funext (fun i => funext (p.relayAt_eq s d f i))]
  exact c.cost_row a (p.starts s) (fun u => runout f (u+d)) _
    (fun _ => c.layer_price a nz h _)

theorem lift_sub {f h : Fabric} {v w : ℚ}
    (left : Weigh R (c.layer a f) v) (right : Weigh R (c.layer a h) w) :
    Weigh R (c.layer a (fun i t => f i t - h i t)) (v-w) := by
  rw [funext (c.layer_sub a f h)]
  exact left.sub right

theorem lift_add {f h : Fabric} {v w : ℚ}
    (left : Weigh R (c.layer a f) v) (right : Weigh R (c.layer a h) w) :
    Weigh R (c.layer a (fun i t => f i t + h i t)) (v+w) := by
  rw [funext (c.layer_add a f h)]
  exact left.add right

theorem excess (nz : R ≠ 0) (s : Packet.Track) :
    Weigh R (c.layer a (fun i t => p.stash s i t - p.earn s i t))
      (p.cues.map fun e => R^(c.atCell a 0 (e.1-Pace.jump s)) *
        (e.2.stored s (R^c.pitch) - e.2.pay s (R^c.pitch))).sum := by
  have lane : (fun i t => p.stash s i t - p.earn s i t) =
      p.scatter (Pace.jump s) (fun a i => lamp (i ∈ a.bits s) - wave s a i) := by
    funext i t
    simp only [Plan.stash,Plan.earn,Plan.scatter,sub_mul,Finset.sum_sub_distrib]
  rw [lane]
  exact c.packets a p nz _ _ _ fun k => Freight.excess (zpow_ne_zero _ nz) k s

end Angles

end

end Planar.Relay
