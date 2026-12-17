import Planar.RelayCadenceGate

/-!
# The finish gate one frame after the negative digit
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

namespace Plan

variable {m : Rig} {i : ℕ} {d : ℤ}

theorem wait_finish (early : i+1 < target) (small : |d| < 100) :
    Aligned m (instant i) (finish : Plan g target) ((finish : Plan g target).tried m i d) (-d) 0 := by
  refine ⟨by rw [abs_neg]; omega,by decide,fun h => (h rfl).elim,?_,
    tried_rate _ _ _ (by unfold instant; omega)⟩
  have cost := finish_tail (g := g) m target (by unfold instant; omega : instant i+1 ≤ 2*target)
  convert cost.relax (by norm_num : (4:ℚ) ≤ 100000) using 1
  simp only [tried,credit]
  rw [← Rig.waitFor,instant,m.pair_time,Int.cast_neg,Int.cast_zero]
  ring

theorem due_finish (time : i+1 = target) (small : |d| < 100) :
    Aligned m (instant i) (finish : Plan g target) ((finish : Plan g target).tried m i d)
      (-1-d) 0 := by
  refine ⟨abs_le.mpr (by have := abs_lt.mp small; omega),by decide,fun h => (h rfl).elim,?_,
    tried_rate _ _ _ (by unfold instant; omega)⟩
  rw [show instant i = 2*target by unfold instant; rw [time]]
  convert (m.finish_cost target).neg.relax (by norm_num : (3:ℚ) ≤ 100000) using 1
  simp only [tried,credit,prediction,time]
  rw [show m.r^(m.plate.frame*(2*target)) = m.Z^target from m.pair_time _]
  push_cast
  ring

theorem finish_data (time : i+1 = target) (u : ℚ) :
    ((finish : Plan g target).tried m i (-1)).eval u = (finish : Plan g target).prediction m +
    m.r^(m.plate.frame*(finish : Plan g target).extent)*(Beam.last m).eval u := by
  simp only [tried,credit]
  rw [eval,prediction,extent,Beam.last_eval,time,pow_succ _ (i+1),time,
    show m.plate.frame*(2*target+1)=2*m.plate.frame*target+m.plate.frame by ring,
    pow_add,m.period]
  have nz := pow_ne_zero m.plate.frame m.r_ne
  field_simp
  push_cast
  ring

end Plan

theorem Grid.Retains.finish {p q : Plan g target} {n : ℕ} (h : Retains p q n)
    (pos : 0 < n) : p = .finish ↔ q = .finish := by
  have eq := h.style pos.ne'
  cases p <;> cases q <;> simp [Plan.style] at eq ⊢

end

end Planar.Relay
