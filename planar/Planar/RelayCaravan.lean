import Planar.RelayMount

/-!
# The convoy list of a plan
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

/-- Frame and slot of the first activation, advanced to its marker. -/
def anchor (s : Slot g target) (u : ℤ) := c.socket (some s) 0 u + c.lag

/-- Ordinary train indexed by marker time in digits. -/
def train (s : Slot g target) (u : ℤ) := Convoy.train (digitAt (c.anchor s u))

/-- Include both sides of every pair at each of their start times. -/
def trainsOf (p : Plan g target) :=
  Finset.univ.toList.flatMap fun s => (p.starts s).map (c.train s)

/-- Ordinary trains and event packets; the end pin is billed separately. -/
def caravan (m : Rig) (p : Plan g target) := c.trainsOf p ++ p.cues.map (Plan.send m)

theorem trains_sum (p : Plan g target) (f : Convoy → ℚ) :
    ((c.trainsOf p).map f).sum =
      ∑ s, ((p.starts s).map fun u => f (c.train s u)).sum := by
  rw [trainsOf,List.map_flatMap,List.flatMap_def,List.sum_flatten,List.map_map,← List.sum_toFinset _ (Finset.nodup_toList _),
    Finset.toList_toFinset]
  simp [List.map_map,Function.comp_def]

theorem forecast (m : Rig) (p : Plan g target) :
    ((c.caravan m p).map (Convoy.signal m)).sum = p.prediction m := by
  rw [caravan,List.map_append,List.sum_append,c.trains_sum,p.sum]
  simp [train,Convoy.signal]

end Angles

namespace Mounted
variable {m : Rig} {c : Angles g target} (a : Mounted c m)

include a

theorem anchor_price (s : Slot g target) (u : ℤ) :
    m.r^(digitAt (c.anchor s u)) = m.block^(c.socket (some s) 0 u)*m.r^m.plate.lag := by
  rw [← m.block_at,Angles.anchor,a.delay]

theorem train_price (s : Slot g target) (u : ℤ) :
    Convoy.cost m (c.train s u) = m.block^(c.socket (some s) 0 u)*wheel (m.block^c.pitch) := by
  rw [Angles.train,Convoy.cost,a.horizontal]
  refine mul_right_cancel₀ (pow_ne_zero m.plate.lag m.r_ne) ?_
  rw [Convoy.elevated,a.anchor_price,show ones [0,1,2,3,4,5,6] = D from rfl,
    MatrixMortality.HeptagonalRelay.train]
  ring

theorem pin_price (e : Cue) :
    Convoy.cost m (Plan.send m e) = m.block^(c.socket none 0 (e.1-Pace.H)) *
      value (m.block^c.pitch) (ones e.2.pins) := by
  have found : c.socket none 0 (e.1-Pace.H)+c.lag = e.1*c.width := by
    rw [Angles.socket,Angles.atCell,Angles.button,Angles.time,Angles.lag]
    ring
  refine mul_right_cancel₀ (pow_ne_zero m.plate.lag m.r_ne) ?_
  rw [Plan.send,Convoy.cost,Convoy.elevated,zpow_natCast,a.horizontal,
    mul_right_comm,← a.delay,found,a.time]

theorem end_price (n : ℕ) :
    Convoy.load m (m.plate.frame*n : ℕ) [0] = m.block^(c.socket none 0 (n-Pace.H)) := by
  have found : c.socket none 0 (n-Pace.H)+c.lag = n*c.width := by
    rw [Angles.socket,Angles.atCell,Angles.button,Angles.time,Angles.lag]
    ring
  refine mul_right_cancel₀ (pow_ne_zero m.plate.lag m.r_ne) ?_
  rw [Convoy.elevated,zpow_natCast,← a.delay,found,a.time]
  simp [ones,value]

end Mounted

end

end Planar.Relay
