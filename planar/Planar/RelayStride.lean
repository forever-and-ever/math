import Planar.RelayMistaken

/-!
# Crossing from any even port to the next tick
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

variable (high : 180*beat ≤ target) {p : Plan g target} {i n l : ℕ}
  {s : Cursor} {d : ℤ} {y : Beam}
include high

theorem even_boundary (seat : Standing p i s n)
    (early : p = .launch → (instant i:ℤ) ≤ Pace.J) (small : |d| < 100)
    (read : AtCut m c p (c.baseAt (instant i)) (p.tried m i d) y) :
    Passage m c s n d (c.baseAt (instant i)) y := by
  cases seat with
  | line hi here => exact h.regular high hi here small read
  | terminal hi => exact h.terminal high hi small read
  | mistaken => exact h.mistaken high (early rfl) small read

theorem odd_boundary (seat : Standing p i s n) (small : |d| < 100)
    (read : AtCut m c p (c.baseAt (2*i+1)) (p.tried m i d) y) :
    Passage m c s n d (c.baseAt (2*i+1)) y := by
  refine h.traverse high seat.room read (h.odd seat small) ?_
  intro _ entry q keep t cut
  obtain ⟨next,eq⟩ := seat.renew high keep (by omega) le_rfl m d
  rw [eq] at cut
  rw [show 2*i+1+1 = instant i by unfold instant; omega] at cut ⊢
  refine h.even_boundary high next ?_ small cut
  intro actual
  have chosen := (keep.launch (by omega)).mpr actual
  have one : p.excursion = 1 := by rw [chosen]; rfl
  have early := seat.stray (by omega)
  rw [one,mul_one,neg_eq_zero,toll_eq] at entry
  unfold instant
  omega

theorem stride (seat : Standing p i s n) (small : |d| < 100)
    (low : c.baseAt (2*i) ≤ l) (hi : l ≤ c.port (2*i))
    (read : AtCut m c p l (p.tried m i d) y) :
    Passage m c s n d l y := by
  have before : 2*i < p.extent := by have := seat.room; omega
  refine h.crossing high before low hi read (h.postponement seat small) ?_
  intro q keep t cut
  obtain ⟨next,eq⟩ := seat.renew high keep le_rfl (by omega) m d
  rw [eq] at cut
  exact h.odd_boundary high next small cut

end Drawing.Built

end

end Planar.Relay
