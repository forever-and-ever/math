import Planar.RelayParallax

/-!
# Exact comparison followed by the untouched remainder of the frame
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

/-- Delays strictly after n are immaterial to the tests on this frame.
The launch error is in the opposite orientation to the digit error. -/
structure Aligned (m : Rig) (n : ℕ) (p : Plan g target) (data : Beam) (a b : ℤ) : Prop where
  digit : |a| ≤ 200
  entry : |b| ≤ 1
  phase : b ≠ 0 → (n:ℤ) = Pace.J
  drift : Behind m 100000 (m.plate.frame*(n+1):ℕ)
    (p.prediction m-data.bias-(m.r^(m.plate.frame*n)*a-(1+m.dial.edge)*b))
  rate : Behind m 100000 (m.plate.frame*(n+1):ℕ) data.rate

namespace Aligned

variable {m : Rig} {p : Plan g target} {n : ℕ} {data : Beam}

theorem exact (s : Aligned m n p data 0 0) : Postponed m (n+1) p data := by
  have d := s.drift
  simp only [Int.cast_zero,mul_zero,sub_zero] at d
  exact ⟨by rw [mul_comm m.dial.gain]; exact (d.times m.gain_cost).relax (by norm_num : (100000:ℚ)*2 ≤ 1000000),s.rate⟩

end Aligned

namespace Drawing.Built

variable {c : Angles g target} {m : Rig} (h : c.drawing.Built c.allowance m)
include h

variable {n : ℕ} {data y : Beam} {p : Plan g target} {leave gate : Beam → Prop}
  {a b : ℤ}

theorem inspect (high : 180*beat ≤ target) (before : n < p.extent)
    (read : AtCut m c p (c.baseAt n) data y) (ok : Aligned m n p data a b)
    (cost : ∀ w, c.baseAt n+w = c.port n →
      Covered m c p (c.baseAt n) w data (c.flaw n a b))
    (next : a = 0 → b = 0 → ∀ t, AtCut m c p (c.port n) data t →
      Panel m leave gate false (fringe m t)) :
    Shield m leave gate (c.baseAt n) y := by
  obtain ⟨d,len⟩ := Nat.exists_eq_add_of_lt (c.ordered n).1
  have endAt : c.baseAt n+(d+1) = c.port n := by omega
  have s : c.Section p n (c.baseAt n) d :=
    ⟨le_rfl,endAt.le.trans (c.ordered n).2.le,before⟩
  apply h.guarded high s read (c.slight ok.digit (ok.entry.trans (by decide))) (cost _ endAt)
  intro x t prop line passed
  obtain ⟨rfl,rfl⟩ := c.inspected high prop.safe prop.past endAt passed
  rw [Angles.reading,c.checked_row prop.safe prop.past endAt] at line
  have cut := read.step rfl line
  rw [endAt] at cut
  exact next rfl rfl t cut

end Drawing.Built

end

end Planar.Relay
