import Planar.RelayVote

/-!
# Internal vertices balance before and after every shift

The previous-frame terms are taken from late copies. This keeps
the sources distinct even on a loop edge. The equality at column
zero will refute an illegal choice of the next record.
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

variable {g : Scale} {target n : ℕ} {p : Plan g target} {i t : ℤ}
  {x : Grid g target}

namespace Grid

/-- Edges which have an obligation at v. -/
def incoming (v : Plan.Card g target) : Driver g target :=
  {e | Plan.Owes e ∧ e.val.2 = v}

/-- Edges which must pay an obligation at v. -/
def outgoing (v : Plan.Card g target) : Driver g target :=
  {e | ¬Plan.Begins e ∧ e.val.1 = v}

/-- Signed test at v. -/
def net (x : Grid g target) (v : Plan.Card g target) (i t : ℤ) :=
  x.count false (outgoing v) i t - x.count true (incoming v) i (t-1)

/-- All previous choices, including silence before frame zero. -/
def Follows (x : Grid g target) (p : Plan g target) (t : ℤ) :=
  ∀ s i u, u < t → x s i u = p.grid s i u

theorem count_previous (prior : x.Follows p t) (lo : 0 ≤ i) (hi : i ≤ 6)
    (b : Bool) (f : Driver g target) {u : ℤ} (past : u < t) :
    x.count b f i u = lamp (p.Sends f (u-i*Pace.J)) := by
  rw [← p.count f b lo hi]
  exact Finset.sum_congr rfl fun _ _ => congrArg (· * _) (prior _ _ _ past)

end Grid

namespace Plan

theorem incoming (p : Plan g target) (v : Card g target) (n : ℕ) :
    p.Sends (Grid.incoming v) ((n:ℤ)-1) ↔ p.Demand n v := by
  constructor
  · rintro ⟨j,eq,e,h,hit⟩
    exact ⟨j,e,by omega,h,hit⟩
  · rintro ⟨j,e,eq,h,hit⟩
    exact ⟨j,by omega,e,h,hit⟩

theorem outgoing (p : Plan g target) (v : Card g target) (n : ℕ) :
    p.Sends (Grid.outgoing v) n ↔ Supply (p.fires n) v := by
  rw [sends,bank_nat]
  rfl

theorem balanced (p : Plan g target) (v : Card g target) (t : ℤ) :
    p.Sends (Grid.outgoing v) t ↔ p.Sends (Grid.incoming v) (t-1) := by
  rcases lt_or_ge t 0 with before | pos
  · exact iff_of_false (fun h => before.not_ge h.active.1)
      (fun h => by have := h.active.1; omega)
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le pos
    rw [outgoing,incoming]
    exact (p.flow n).balance v

theorem net (p : Plan g target) (v : Card g target) (i t : ℤ) :
    p.grid.net v i t = 0 := by
  by_cases valid : 0 ≤ i ∧ i ≤ 6
  · rw [Grid.net,p.count _ _ valid.1 valid.2,p.count _ _ valid.1 valid.2,
      sub_eq_zero,lamp.iff,show t-1-i*Pace.J=t-i*Pace.J-1 by ring]
    exact p.balanced v _
  · have off (s : Slot g target) (u : ℤ) : p.grid (some s) i u = 0 :=
      p.switched.off _ _ _ valid
    simp [Grid.net,Grid.count,off]

end Plan

namespace Grid

theorem obey (safe : Switched x) (prior : x.Follows p n) (one : Bit (x.total 0 n))
    (matchAt : ∀ v, x.net v 0 n = 0) : p.Flow n (x.ballot n) := by
  have small := (capacity safe n).mp one
  refine ⟨small,fun v => ?_⟩
  have same := matchAt v
  rw [net,count_eq safe small,count_previous prior (le_refl _) (by decide) _ _ (by omega),
    zero_mul,sub_zero,p.incoming,sub_eq_zero,lamp.iff] at same
  exact same

end Grid
end

end Planar.Relay
