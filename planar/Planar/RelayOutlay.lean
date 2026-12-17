import Planar.RelayCaravan

/-!
# Exact cost of all optional activations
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

variable (c : Angles g target)

theorem fire_layers (x : Grid g target) (z : ℤ) :
    c.fire x z = ∑ s : Site g target, c.layer (.button s) (x s) z := by
  simp only [fire,layer,lay]
  cases c.locate z with
  | none => simp
  | some v =>
    obtain ⟨a,i,t,hi⟩ := v
    cases a <;> simp [Grid.commands]

end Angles

namespace Mounted
variable {m : Rig} {c : Angles g target} (a : Mounted c m) (p : Plan g target)
include a

theorem ordinary (s : Slot g target) :
    Weigh m.block (c.layer (.button (some s)) (p.grid (some s)))
      ((p.starts s).map fun u => Convoy.cost m (c.train s u)).sum := by
  have sends : p.grid (some s) = p.relayAt s 0 (fun j => sectionBit j 0) :=
    funext fun i => funext fun t => p.emits s i t
  rw [sends]
  simp only [a.train_price,Angles.socket]
  simpa only [add_zero] using
    c.trains (.button (some s)) p m.block_ne s 0 (Freight.seven _)

theorem post :
    Weigh m.block (c.layer (.button none) (p.grid none))
      (((p.cues.map (Plan.send m)).map (Convoy.cost m)).sum +
       Convoy.load m (m.plate.frame*p.extent : ℕ) [0]) := by
  have pins := c.packets (.button none) p m.block_ne Pace.H
    (fun e i => lamp (i ∈ e.pins)) (fun e => value (m.block^c.pitch) (ones e.pins))
    (Freight.pin _)
  have last := c.layer_price (.button none) m.block_ne
    (Freight.point _ (show Narrow 0 by unfold Narrow; decide)) (p.extent-Pace.H)
  rw [funext (fun i => funext (p.pins i)),List.map_map,a.end_price]
  simp only [Function.comp_def,a.pin_price,Angles.socket]
  rw [zpow_zero,mul_one] at last
  exact c.lift_add _ pins last

theorem extra :
    Weigh m.block (c.fire p.grid)
      (Ledger.extra m (c.caravan m p) (m.plate.frame*p.extent)) := by
  have trains := Weigh.sum (s := Finset.univ)
    (a := fun s => c.layer (.button (some s)) (p.grid (some s)))
    (b := fun s => ((p.starts s).map fun u => Convoy.cost m (c.train s u)).sum)
    (fun s _ => a.ordinary p s)
  have equality : c.fire p.grid = fun z => c.layer (.button none) (p.grid none) z +
      ∑ s : Slot g target, c.layer (.button (some s)) (p.grid (some s)) z := by
    funext z
    rw [c.fire_layers,Fintype.sum_option]
  rw [equality,Ledger.extra,Angles.caravan,List.map_append,List.sum_append,
    c.trains_sum,add_assoc,add_comm]
  exact (a.post p).add trains

end Mounted

end

end Planar.Relay
