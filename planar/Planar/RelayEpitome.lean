import Planar.RelayAfterglow

/-!
# Full residue and marker accounts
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

theorem slow :
    Weigh m.block (c.lay p.slow)
      (((c.caravan m p).map (Convoy.net m)).sum + m.plate.challenge -
       m.r^(m.plate.frame*p.extent)*
         (Convoy.advance m*m.plate.challenge + m.plate.twin*m.plate.x⁻¹)) := by
  have trains := Weigh.sum (s := Finset.univ) (a := c.lifted p)
    (b := fun s => ((p.starts s).map fun t => Convoy.net m (c.train s t)).sum)
    (fun s _ => a.lifted p s)
  rw [funext (c.slow_eq p),Angles.caravan,List.map_append,List.sum_append,c.trains_sum]
  convert (a.central p).add trains using 1
  abel

theorem ink :
    Weigh m.block (c.lay p.ink)
      (c.thorns m.block * Ledger.extra m (c.caravan m p) (m.plate.frame*p.extent) +
       (((c.caravan m p).map (Convoy.net m)).sum + m.plate.challenge -
        m.r^(m.plate.frame*p.extent)*
          (Convoy.advance m*m.plate.challenge + m.plate.twin*m.plate.x⁻¹))) := by
  rw [show p.ink = p.grid.splash + p.slow from rfl,funext (c.lay_add p.grid.splash p.slow)]
  exact (a.splash p).add (a.slow p)

end Mounted

namespace Ledger
variable (m : Rig)

/-- Value of all three deviations from the periodic background:
ordinary socket fills, field changes, and markers one digit earlier. -/
def delta (hood pressed ink markers : ℚ) := hood*pressed+ink+m.r⁻¹*markers

theorem pins (n : ℕ) :
    Convoy.load m (n:ℤ) [0] * m.r^m.plate.lag = m.r^n := by
  rw [Convoy.elevated,zpow_natCast]
  simp [MatrixMortality.HeptagonalRelay.ones,MatrixMortality.HeptagonalRelay.value]

theorem combine (l : List Convoy) (n : ℕ) {hood fast : ℚ}
    (quick : Convoy.quick m = hood+fast) :
    let z := m.r^(m.plate.frame*n)
    let cost := extra m l (m.plate.frame*n)
    let ink := fast*cost + ((l.map (Convoy.net m)).sum + m.plate.challenge -
      z*(Convoy.advance m*m.plate.challenge + m.plate.twin*m.plate.x⁻¹))
    repeatAt m m.plate.bed n + delta m hood cost ink (m.r^m.plate.lag*cost) =
      display m l n := by
  have bill := Convoy.net_cost m l
  have last := pins m (m.plate.frame*n)
  dsimp only [delta,display,extra]
  rw [quick]
  linear_combination bill + m.r⁻¹*last

end Ledger

end

end Planar.Relay
