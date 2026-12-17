import Planar.RelayBounty

/-!
# The first full guard in each copy of the background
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

open HeptagonalRelay

/-- The entire head including the five reserved ones. -/
def arch (k : ℤ) := filled k ++ List.replicate 5 1

theorem arch_length (k : ℤ) : (arch k).length = 26 := rfl

theorem Angles.guard (c : Angles g target) : ∃ t, c.cloth = arch 0 ++ t := by
  obtain ⟨w,eq⟩ := Nat.exists_eq_succ_of_ne_zero c.width_up.ne'
  rw [Angles.cloth,eq,Angles.carpet,Gird.succ,Window.display,Gird.cell,c.layout_start,
    Function.comp_apply,c.origin_black]
  simp only [Tile.window,Tile.read,bare,Atom.settled,Atom.raw,List.replicate_succ,
    List.append_assoc,arch]
  exact ⟨_,rfl⟩

namespace Drawing

theorem mass_tail (l t : List ℤ) : mass t ≤ mass (l++t) := by
  simp only [mass,List.map_append,List.sum_append]
  exact Nat.le_add_left ..

end Drawing

open HeptagonalRelay Beam

namespace Drawing.Built

variable {B : ℕ} {c : Angles g target} {m : Rig} (h : c.drawing.Built B m)
include h

theorem depth : Deferred m.place c.drawing.budget 26 (m.plate.bed-pack m.q (arch 0) 0) := by
  obtain ⟨t,line⟩ := c.guard
  have le : Drawing.mass t ≤ c.drawing.budget := by
    apply le_trans _ (Nat.le_add_left (Drawing.mass c.drawing.bed) (Drawing.mass c.drawing.taps))
    change Drawing.mass t ≤ Drawing.mass (c.cloth.drop 2)
    rw [line]
    exact Drawing.mass_tail ((arch 0).drop 2) t
  refine ⟨_,(Drawing.bound t m.place h.small.small).relax (Nat.cast_le.mpr le),?_⟩
  rw [h.background,line,pack_append,← zero_add (pack m.q t 0),
    Plate.Ready.pack_shift,arch_length,add_sub_cancel_left,zero_add]

theorem deep_frame : 26 ≤ m.plate.frame := by
  have := h.mounted.frame
  have := size_digit c.width_pos
  omega

theorem deep_pitch : 26 ≤ m.plate.pitch := by
  have := h.mounted.pitch
  have := size_digit c.enough.1
  omega

theorem deep_challenge : Deferred m.place 2 26 m.plate.challenge := by
  have := h.mounted.left
  have := h.mounted.right
  have := size_digit (c.query_pos false)
  have := size_digit (c.query_pos true)
  have lo : 26 ≤ m.plate.left := by omega
  have hi : 26 ≤ m.plate.right := by omega
  exact ((Deferred.power m.place h.small.small lo).neg.sub
    (Deferred.power m.place h.small.small hi)).relax (by norm_num)

end Drawing.Built

end

end Planar.Relay
