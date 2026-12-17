import Planar.RelayClosing

/-!
# The continuation at an honest interior cut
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

namespace Angles

variable (c : Angles g target) (p : Plan g target)

/-- Honest suffix beginning at cell l, with all data predicted correctly. -/
def remain (l : ℕ) := c.layout.row (c.design p) l (c.baseAt p.extent-l)

/-- The entire unconsumed reader value under that hypothesis. -/
def nest (m : Rig) (l : ℕ) :=
  Window.roll m (c.remain p l) (threshold m (Beam.fixed 0))

theorem spelling_split {l : ℕ} (le : l ≤ c.baseAt p.extent) :
    c.spelling p = c.layout.row (c.design p) 0 l ++ c.remain p l := by
  rw [spelling,← Nat.add_sub_of_le le,Gird.append,zero_add,remain]

theorem remain_rate (m : Rig) (l : ℕ) : (c.nest p m l).rate = 0 := by
  have zero (w : List Window) (x : Beam) (h : x.rate = 0) :
      (Window.roll m w x).rate = 0 := by
    induction w with
    | nil => exact h
    | cons a w ih =>
      rw [Window.roll,Window.point,Atom.aperture,Beam.prepend,undo]
      split <;> simp [Beam.add,spacer,Beam.prepend,ih]
  rw [nest,threshold_zero]
  exact zero _ _ rfl

end Angles

namespace Drawing.Built

variable {B : ℕ} {c : Angles g target} {m : Rig} (h : c.drawing.Built B m)
  (p : Plan g target)
include h

theorem nested (high : 180*beat ≤ target) {l : ℕ} (le : l ≤ c.baseAt p.extent) :
    AtCut m c p l (Beam.fixed (p.prediction m)) (c.nest p m l) := by
  intro u
  have balance := h.threshold_at p high u
  have cut := c.layout.net_add m (c.design p) 0 l (c.baseAt p.extent-l)
  rw [zero_add,Nat.add_sub_of_le le] at cut
  rw [cut] at balance
  rw [Angles.nest,Angles.remain,Gird.exchange,← Nat.cast_add,Nat.add_sub_of_le le,← add_assoc]
  exact balance

end Drawing.Built

end

end Planar.Relay
