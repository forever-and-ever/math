import Planar.RelayDefray

/-!
# A uniform allowance before choosing the two places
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

namespace Angles

variable (c : Angles g target)

/-- Enough for the background quotient, outstanding writes, and both
coefficients of an unopened suffix. -/
def allowance := 10^13 + 100*(Fintype.card (Jet g target) + Fintype.card (Jet g target)*c.lag.toNat +
  c.width.toNat*27 + c.drawing.budget)

end Angles

open HeptagonalRelay Beam

namespace Drawing.Built

variable {c : Angles g target} {m : Rig} (h : c.drawing.Built c.allowance m)
include h

theorem spare : 4*(202+2*Fintype.card (Jet g target)) ≤ m.radius := by
  apply le_trans _ h.budgeted
  unfold Angles.allowance
  omega

theorem large : 10^13 ≤ m.radius := (Nat.le_add_right ..).trans h.budgeted

theorem cap : (10:ℚ)^13 + 100*c.drawing.budget ≤ m.radius := by
  have le : 10^13 + 100*c.drawing.budget ≤ m.radius := by
    apply le_trans _ h.budgeted
    unfold Angles.allowance
    omega
  exact_mod_cast le

theorem rates : (1000000:ℚ) ≤ m.radius/1000000 := by
  have size : (10:ℚ)^13 ≤ m.radius := by exact_mod_cast h.large
  linarith

theorem margins :
    (m.radius:ℚ)/2 + (1000000+(Fintype.card (Jet g target)*(c.lag:ℚ)+(c.width:ℚ)*27)) ≤ m.radius := by
  have size : 10^13 + 100*(Fintype.card (Jet g target)*c.lag.toNat + c.width.toNat*27) ≤ m.radius := by
    apply le_trans _ h.budgeted
    unfold Angles.allowance
    omega
  have lim : (10:ℚ)^13 + 100*(Fintype.card (Jet g target)*(c.lag.toNat:ℚ) + (c.width.toNat:ℚ)*27)
      ≤ m.radius := by exact_mod_cast size
  rw [show (c.width.toNat:ℚ) = c.width by exact_mod_cast c.width_cast,
      show (c.lag.toNat:ℚ) = c.lag by exact_mod_cast Int.toNat_of_nonneg c.lag_pos.le] at lim
  have pos : (0:ℚ) ≤ m.radius := by positivity
  linarith

end Drawing.Built

end

end Planar.Relay
