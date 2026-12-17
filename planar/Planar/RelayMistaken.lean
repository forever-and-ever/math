import Planar.RelayRequiem

/-!
# A mistaken opening after reflection survives only up to J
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

open HeptagonalRelay Beam

namespace Drawing.Built

variable {B : ℕ} {c : Angles g target} {m : Rig} (h : c.drawing.Built B m)
include h

theorem false_start {i : ℕ} {d : ℤ} (early : (instant i:ℤ) ≤ Pace.J)
    (small : |d| < 100) :
    Aligned m (instant i) (.launch : Plan g target)
      ((Plan.launch : Plan g target).tried m i d) (-d) (-toll (instant i)) := by
  refine ⟨by rw [abs_neg]; omega,?_,?_,?_,Plan.tried_rate _ _ _ (by unfold instant; omega)⟩
  · rw [abs_neg]; unfold toll lamp; split <;> decide
  · intro ne
    exact of_not_not fun bad => ne (by rw [(toll_eq _).mpr bad,neg_zero])
  have le : instant i+1 ≤ 200*spanBeat := by
    have := Pace.order
    unfold Pace.H at this
    omega
  have bound := (h.toll_due early).add (slip (m.entry_cost g) le)
  convert bound.relax (by norm_num : (2:ℚ)+1 ≤ 100000) using 1
  simp only [Plan.prediction,Plan.tried,Plan.credit,Int.cast_neg]
  rw [← Rig.waitFor,instant,m.pair_time]
  ring

end Drawing.Built

namespace Drawing.Built

variable {c : Angles g target} {m : Rig} (h : c.drawing.Built c.allowance m)
include h

theorem mistaken (high : 180*beat ≤ target) {i : ℕ} {d : ℤ} {y : Beam}
    (early : (instant i:ℤ) ≤ Pace.J) (small : |d| < 100)
    (read : AtCut m c .launch (c.baseAt (instant i))
      ((Plan.launch : Plan g target).tried m i d) y) :
    Passage m c (.band .reflection) i d (c.baseAt (instant i)) y := by
  have active := (Plan.launch : Plan g target).through high early
  refine h.scrutiny high active read (h.false_start early small) ?_
  intro digit entry _ t cut
  have done : d = 0 := by omega
  subst d
  have ne := (toll_eq _).mp (neg_eq_zero.mp entry)
  exact take_step (.inl ⟨rfl,rfl,rfl⟩) (.mistaken (lt_of_le_of_ne early ne))
    (by simp [Plan.credit]) cut

end Drawing.Built

end

end Planar.Relay
