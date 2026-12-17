import Planar.RelayFlare

/-!
# The high train account, both challenges included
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

/-- Total weight of the anchors of one family of trains. -/
def Angles.lump (c : Angles g target) (p : Plan g target) (m : Rig) (s : Slot g target) :=
  ((p.starts s).map fun t => m.block^(c.anchor s t)).sum

namespace Mounted

variable {m : Rig} {c : Angles g target} (a : Mounted c m) (p : Plan g target)
  (s : Slot g target) (u : Stripe)
include a

theorem grouped {f : ℤ → ℤ} {v : ℚ} (h : Freight m.plate.x f v) :
    Weigh m.block (c.layer (.track u (.high s)) (p.relayAt s Pace.H f))
      (m.block^(c.stripe u)*(c.lump p m s * v)) := by
  rw [← a.horizontal] at h
  have cost := c.trains (.track u (.high s)) p m.block_ne s Pace.H h
  simp only [c.high_time,zpow_add₀ m.block_ne,mul_assoc] at cost
  rw [Angles.lump,← List.sum_map_mul_right,← List.sum_map_mul_left]
  exact cost

theorem chirp :
    Weigh m.block (c.layer (.track u (.high s)) (p.chirp s))
      (m.block^(c.stripe u)*(c.lump p m s * value m.plate.x N)) :=
  a.grouped p s u (Freight.teeth _)

theorem direct :
    Weigh m.block (c.layer (.track u (.high s)) (p.grid (some s)))
      (m.block^(c.stripe u)*(c.lump p m s * (Convoy.advance m * wheel m.plate.x))) := by
  have sends : p.grid (some s) = p.relayAt s 0 (fun j => sectionBit j 0) :=
    funext fun i => funext fun t => p.emits s i t
  have eq (t : ℤ) :
      m.block^(c.atCell (.track u (.high s)) 0 (t+0))*wheel (m.block^c.pitch) =
      m.block^(c.stripe u)*(m.block^(c.anchor s t)*(Convoy.advance m*wheel m.plate.x)) := by
    have pivot : c.atCell (.track u (.high s)) 0 (t+0) =
        c.stripe u + c.anchor s t + -(Pace.H*c.width) := by
      rw [← c.high_time u s t,Angles.atCell,Angles.atCell,Angles.time,Angles.time]
      ring
    rw [pivot,zpow_add₀ m.block_ne,zpow_add₀ m.block_ne,a.retreat,a.horizontal]
    ring
  have price := c.trains (.track u (.high s)) p m.block_ne s 0 (Freight.seven _)
  simp only [eq] at price
  rw [sends,Angles.lump,← List.sum_map_mul_right,← List.sum_map_mul_left]
  exact price

theorem streak :
    Weigh m.block (c.layer (.track u (.high s)) (p.streak s))
      (m.block^(c.stripe u)*(c.lump p m s * ((Convoy.advance m-1)*wheel m.plate.x))) := by
  have lift : (fun i t => p.grid (some s) i (t-Pace.H)) =
      p.relayAt s Pace.H (fun j => sectionBit j 0) := by
    funext i t
    simp only [p.emits,Plan.relayAt,sub_zero]
  have late := a.grouped p s u (Freight.seven _)
  rw [← lift] at late
  rw [sub_mul,one_mul,mul_sub,mul_sub]
  exact c.lift_sub _ (a.direct p s u) late

theorem lifted :
    Weigh m.block (c.lifted p s)
      ((p.starts s).map fun t => Convoy.net m (c.train s t)).sum := by
  have cost := a.quad (d := .high s) (fun b => a.chirp p s (.signal b))
    (fun b => a.streak p s (.challenge b))
  simp only [Angles.train,Convoy.net_train,← m.block_at]
  rw [List.sum_map_mul_right]
  convert cost using 1
  · rfl
  · unfold Angles.lump
    ring

end Mounted

end

end Planar.Relay
