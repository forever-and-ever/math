import Planar.RelayOddExit

/-!
# Silence before a finish and its sole admissible final tick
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

variable {c : Angles g target} {m : Rig} (h : c.drawing.Built c.allowance m)
include h

variable {i : ℕ} {d : ℤ} {y : Beam}

theorem terminal (high : 180*beat ≤ target) (hi : i < target) (small : |d| < 100)
    (read : AtCut m c .finish (c.baseAt (instant i))
      ((Plan.finish : Plan g target).tried m i d) y) :
    Passage m c (.band .reflection) i d (c.baseAt (instant i)) y := by
  have active : instant i < (Plan.finish : Plan g target).extent := by
    rw [Plan.extent,instant]; omega
  rcases Nat.eq_or_lt_of_le hi with time|earlier
  · have due : i+1 = target := time
    refine h.traverse high active read (Plan.due_finish due small) ?_
    intro digit _ q keep t cut
    have last := (keep.finish (by unfold instant; omega)).mp rfl
    subst q
    have done : d = -1 := by omega
    subst d
    have line : instant i+1 = (Plan.finish : Plan g target).extent := by
      rw [instant,Plan.extent,due]
    rw [line] at cut ⊢
    exact h.harbor high cut (Plan.finish_data due) h.final_fare (.inr ⟨rfl,due,rfl,rfl⟩)
  · apply h.scrutiny high active read (Plan.wait_finish earlier small)
    intro digit _ _ t cut
    have done : d = 0 := by omega
    subst d
    exact take_step (.inl ⟨rfl,rfl,rfl⟩) (.terminal earlier)
      (by simp [Plan.credit]) cut

end Drawing.Built

end

end Planar.Relay
