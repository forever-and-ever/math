import Planar.RelayDrawdown

/-!
# A whole frame, or its untested part after the comparison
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

/-- All unresolved comparisons are at or beyond frame n. -/
structure Postponed (m : Rig) (n : ℕ) (p : Plan g target) (data : Beam) : Prop where
  bias : Behind m 1000000 (m.plate.frame*n:ℕ) (m.dial.gain*(p.prediction m-data.bias))
  rate : Behind m 100000 (m.plate.frame*n:ℕ) data.rate

theorem Postponed.cover {m : Rig} {c : Angles g target}
    {p : Plan g target} {n l w : ℕ} {data : Beam} (h : Postponed m (n+1) p data)
    (a : Mounted c m) (finish : l+w = c.baseAt (n+1)) :
    Covered m c p l w data (fun _ => 0) := by
  constructor
  · have zero : Angles.errors m (fun _ => 0) l w = 0 := by
      simp [Angles.errors,portion]
    rw [zero,sub_zero,finish,a.finish_cut (Nat.succ_pos _)]
    exact h.bias.early (sub_le_self _ zero_le_one)
  · rw [finish,a.finish_cut (Nat.succ_pos _)]
    exact h.rate.early (sub_le_self _ zero_le_one)

namespace Drawing.Built

variable {c : Angles g target} {m : Rig} (h : c.drawing.Built c.allowance m)
include h

variable {n l : ℕ} {data y : Beam} {p : Plan g target} {leave gate : Beam → Prop}

theorem crossing (high : 180*beat ≤ target) (before : n < p.extent)
    (first : c.baseAt n ≤ l) (start : l ≤ c.port n)
    (read : AtCut m c p l data y) (late : Postponed m (n+1) p data)
    (next : ∀ q : Plan g target, Grid.Retains p q n → ∀ t,
      AtCut m c q (c.baseAt (n+1)) data t → Shield m leave gate (c.baseAt (n+1)) t) :
    Shield m leave gate l y := by
  have bound := start.trans_lt (c.ordered n).2
  obtain ⟨d,finish⟩ := Nat.exists_eq_add_of_lt bound
  have endAt : l+(d+1) = c.baseAt (n+1) := by omega
  have s : c.Section p n l d := ⟨first,endAt.le,before⟩
  apply h.guarded high s read c.quiet (late.cover h.mounted endAt)
  intro x t prop line passed
  obtain ⟨q,kept,prior,rows⟩ := c.revision high prop.safe prop.past start endAt passed
  rw [Angles.reading,rows] at line
  have cut := read.step prior line
  rw [endAt] at cut
  exact (next q kept t cut).fringe (by omega)

end Drawing.Built

end

end Planar.Relay
