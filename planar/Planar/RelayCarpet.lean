import Planar.RelayFrameLine

/-!
# Repeating the settled background, including the frame marker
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

theorem Window.display_append (l k : List Window) :
    display (l++k) = display l ++ display k := by
  induction l with
  | nil => rfl
  | cons w l ih => simp only [List.cons_append,display,ih,List.append_assoc]

namespace Angles

variable (c : Angles g target)

/-- The periodic baseline, without the last marker. -/
def carpet (z : ℤ) (n : ℕ) := Window.display (c.layout.row (bare ∘ c.background) z n)

/-- One frame of the actual background. -/
def cloth := c.carpet 0 c.width.toNat ++ [0]

theorem width_cast : (c.width.toNat:ℤ) = c.width := Int.toNat_of_nonneg c.width_pos.le

theorem width_up : 0 < c.width.toNat := by have := c.width_pos; omega

theorem carpet_sum (z : ℤ) (n j : ℕ) :
    c.carpet z (n+j) = c.carpet z n ++ c.carpet (z+n) j := by
  rw [carpet,Gird.append,Window.display_append]
  rfl

theorem cell_repeats {z : ℤ} (pos : 0 < z) :
    c.layout.cell (bare ∘ c.background) (z+c.width) =
    c.layout.cell (bare ∘ c.background) z := by
  have add (u : ℤ) (h : 0 < u) : c.layout (u+c.width) = c.layout u := by
    have fresh := add_pos h c.width_pos
    simpa using c.layout_repeats (t := 1) h.ne' (by simpa using fresh.ne')
  have same : c.background (z+c.width) = c.background z := by
    simpa using c.base_repeats z 1
  rw [Gird.cell,Gird.cell,add z pos,show z+c.width+1 = z+1+c.width by omega,
    add (z+1) (by omega),Function.comp_apply,same]
  rfl

theorem rows_repeat {z : ℤ} (pos : 0 < z) (n : ℕ) :
    c.layout.row (bare ∘ c.background) (z+c.width) n =
    c.layout.row (bare ∘ c.background) z n := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [Gird.succ,Gird.succ,c.cell_repeats pos,show z+c.width+1 = z+1+c.width by omega,
      ih (by omega)]

theorem origin_black : c.background 0 = 0 := by simpa using c.background_frame 0

theorem at_width : c.layout c.width = .frame := by
  simpa [c.base_cast] using c.at_frame (by decide : 0 < 1)

theorem carpet_step (n : ℕ) :
    c.carpet c.width (n+1) = 0 :: c.carpet 0 (n+1) := by
  have same : c.background c.width = 0 := by simpa using c.background_frame 1
  have next : c.layout (c.width+1) = c.layout 1 := by
    have positive : 0 < 1+c.width := by have := c.width_pos; omega
    simpa [add_comm] using c.layout_repeats (z := 1) (t := 1) one_ne_zero
      (by simpa using positive.ne')
  rw [carpet,carpet,Gird.succ,Gird.succ,Window.display,Window.display,Gird.cell,Gird.cell,
    zero_add,add_comm c.width,c.rows_repeat (by decide),add_comm _ c.width,next,
    c.at_width,c.layout_start,Function.comp_apply,same,Function.comp_apply,c.origin_black]
  have pad : Tile.frame.pad (c.layout 1) = Tile.head.pad (c.layout 1) := by
    have bound := (c.layout 1).lead_cap
    simp [Tile.pad,Tile.span,Tile.lead,stride]
    omega
  simp only [Tile.window,pad,Tile.read,bare,Atom.settled,Atom.raw,sub_add_cancel,List.cons_append]

theorem carpet_grow {n : ℕ} (pos : 0 < n) :
    c.carpet 0 (c.baseAt (n+1)) = c.cloth ++ c.carpet 0 (c.baseAt n) := by
  have size : 0 < c.baseAt n := Nat.mul_pos c.width_up pos
  have len : c.baseAt (n+1) = c.width.toNat+c.baseAt n := by
    simp [baseAt,Nat.mul_succ,add_comm]
  rw [len,c.carpet_sum,c.width_cast,zero_add,cloth,List.append_assoc]
  obtain ⟨d,eq⟩ := Nat.exists_eq_succ_of_ne_zero size.ne'
  rw [eq,c.carpet_step]
  rfl

end Angles

end

end Planar.Relay
