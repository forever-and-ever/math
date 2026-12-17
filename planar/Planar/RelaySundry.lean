import Planar.RelayDuplex

/-!
# End adjustment and both straight challenge terms
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

namespace Angles

variable (c : Angles g target) (u : Stripe)

theorem main_time (t : ℤ) : c.atCell (.track u .main) 0 t = c.stripe u + t*c.width := by
  rw [atCell,main,time,zero_mul,add_zero,add_comm]

theorem high_time (s : Slot g target) (t : ℤ) :
    c.atCell (.track u (.high s)) 0 (t+Pace.H) = c.stripe u + c.anchor s t := by
  rw [atCell,high,anchor,socket,atCell,button,lag,time,time]
  ring

end Angles

namespace Mounted

variable {m : Rig} {c : Angles g target} (a : Mounted c m) (p : Plan g target)
include a

theorem at_main (u : Stripe) (n : ℕ) :
    m.block^(c.atCell (.track u .main) 0 n) =
    m.block^(c.stripe u) * m.r^(m.plate.frame*n) := by
  rw [c.main_time,zpow_add₀ m.block_ne,a.time]

theorem advanced (u : Stripe) (n : ℕ) :
    m.block^(c.atCell (.track u .main) 0 (n-Pace.H)) =
    m.block^(c.stripe u) * (m.r^(m.plate.frame*n)*Convoy.advance m) := by
  rw [c.main_time,zpow_add₀ m.block_ne,sub_mul,sub_eq_add_neg,
    zpow_add₀ m.block_ne,a.time,a.retreat]

theorem debit (u : Stripe) :
    Weigh m.block (c.layer (.track u .main) p.debit)
      (m.block^(c.stripe u) * (m.r^(m.plate.frame*p.extent)*m.plate.x⁻¹)) := by
  have eq : p.debit = runout (fun i => lamp (i = -1)) p.extent := by
    funext i t
    rw [Plan.debit,runout,← lamp.select,lamp.iff]
    by_cases h : i = -1
    · simp [h,sub_eq_add_neg]
    · simp [h]
  have here := c.layer_price (.track u .main) m.block_ne
    (Freight.point _ (show Narrow (-1) by unfold Narrow; decide)) p.extent
  rw [a.at_main,a.horizontal,zpow_neg_one,mul_assoc] at here
  rw [eq]
  exact here

theorem headwind (u : Stripe) :
    Weigh m.block (c.layer (.track u .main) p.headwind)
      (m.block^(c.stripe u) * (m.r^(m.plate.frame*p.extent)*Convoy.advance m - 1)) := by
  let f := fun i : ℤ => lamp (i = 0)
  have eq : p.headwind =
      fun i t => runout f (p.extent-Pace.H) i t - runout f 0 i t := by
    funext i t
    by_cases h : i = 0
    · subst i
      have same : Trigger.EndPin p t ↔ t = p.extent-Pace.H := by
        rw [Trigger.EndPin]; omega
      simp [Plan.headwind,runout,← lamp.select,f,same]
    · simp [Plan.headwind,runout,f,lamp,h]
  have row (t : ℤ) : Weigh m.block (c.layer (.track u .main) (runout f t))
      (m.block^(c.atCell (.track u .main) 0 t)) := by
    simpa only [zpow_zero,mul_one] using c.layer_price (.track u .main) m.block_ne
      (Freight.point _ (show Narrow 0 by unfold Narrow; decide)) t
  rw [eq,mul_sub,mul_one,← a.advanced]
  have origin := row 0
  rw [c.main_time,zero_mul,add_zero] at origin
  exact c.lift_sub _ (row _) origin

end Mounted

end

end Planar.Relay
