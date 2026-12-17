import Planar.RelayNetting

/-!
# Complete value on the four main strips
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

namespace Mounted

variable {m : Rig} {c : Angles g target} (a : Mounted c m) (p : Plan g target)
include a

theorem signals (u : Stripe) :
    Weigh m.block (c.layer (.track u .main) (Angles.pulses p))
      (m.block^(c.stripe u) * (p.revenue m .signal -
        m.r^(m.plate.frame*p.extent)*m.plate.x⁻¹)) := by
  have sig := a.item p u .signal
  rw [if_neg (by decide),one_mul] at sig
  rw [mul_sub]
  exact c.lift_sub _ sig (a.debit p u)

theorem challenges (u : Stripe) :
    Weigh m.block (c.layer (.track u .main) (Angles.checks p))
      (m.block^(c.stripe u) * ((Convoy.advance m*p.revenue m .before + p.revenue m .after) +
        (m.r^(m.plate.frame*p.extent)*Convoy.advance m-1))) := by
  have early := a.item p u .before
  have late := a.item p u .after
  rw [if_pos rfl] at early
  rw [if_neg (by decide),one_mul] at late
  rw [mul_add,mul_add]
  exact c.lift_add _ (c.lift_add _ early late) (a.headwind p u)

theorem central :
    Weigh m.block (c.central p)
      (((p.cues.map (Plan.send m)).map (Convoy.net m)).sum +
       m.plate.challenge - m.r^(m.plate.frame*p.extent)*
         (Convoy.advance m*m.plate.challenge + m.plate.twin*m.plate.x⁻¹)) := by
  have good := a.quad (d := .main) (fun b => a.signals p (.signal b))
    (fun b => a.challenges p (.challenge b))
  rw [p.return_packets]
  convert good using 1
  · rfl
  · ring

end Mounted

end

end Planar.Relay
