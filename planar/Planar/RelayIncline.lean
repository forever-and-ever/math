import Planar.RelaySentry

/-!
# Finite slopes at all saved ports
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

theorem AtCut.rate {m : Rig} {c : Angles g target} {p : Plan g target}
    {l : ℕ} {data y : Beam} (read : AtCut m c p l data y) :
    m.r^(c.layout.cut l)*y.rate = -m.dial.gain*data.rate := by
  have point := read 0
  have next := read 1
  simp only [eval,input,mul_one,mul_zero,add_zero] at point next
  linear_combination next-point

namespace Angles

variable (c : Angles g target) (m : Rig)

/-- The factor for the first unverified input, with five ones
still waiting and l digits before the centre. -/
def inclination (l : ℕ) :=
  m.r^5 * ((-m.dial.gain)/m.r^(digitAt c.inset - l))

theorem extra (n : ℕ) :
    c.layout.cut (c.port n) =
    digitAt (c.baseAt n) + (digitAt c.inset - (c.layout (c.port n)).lead) := by
  rw [Gird.cut,port,Nat.cast_add,digitAt,digitAt,digitAt,mul_add,add_sub_assoc]

end Angles

namespace Mounted

variable {m : Rig} {c : Angles g target} (a : Mounted c m)
include a

theorem slope {p : Plan g target} {i : ℕ} {y : Beam}
    (read : AtCut m c p (c.port (2*i)) (p.unpaid m i) y) :
    (fringe m y).rate = c.inclination m (c.layout (c.port (2*i))).lead := by
  have eq := read.rate
  rw [c.extra,a.digits,zpow_add₀ m.r_ne,zpow_natCast,← Rig.waitFor,m.pair_time,
    Plan.unpaid,mul_assoc,mul_comm (-m.dial.gain)] at eq
  have rest := mul_left_cancel₀ (pow_ne_zero _ m.clock.nz) eq
  change m.r^5 * y.rate = _
  rw [Angles.inclination,← rest,mul_div_cancel_left₀ _ (zpow_ne_zero _ m.r_ne)]

theorem slopes :
    {r | ∃ s n x, c.sentry m s n x ∧ x.rate = r}.Finite := by
  refine (((Set.finite_Iic 2).image (c.inclination m)).insert (source m).rate).subset ?_
  rintro _ ⟨s,n,x,⟨_,_,rfl⟩|⟨p,i,y,_,_,read,rfl⟩,rfl⟩
  · exact Set.mem_insert ..
  · exact Set.mem_insert_of_mem _ ⟨_,Tile.lead_cap _,(a.slope read).symm⟩

end Mounted

end

end Planar.Relay
