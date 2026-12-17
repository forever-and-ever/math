import Planar.RelayInlay

/-!
# Boundaries and periodicity of the protected layout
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

theorem centre_col : Narrow 0 := by unfold Narrow; decide

namespace Angles

variable (c : Angles g target)

theorem layout_head (z : ℤ) : c.layout z = .head ↔ z = 0 := by
  rw [layout]
  split
  · next h => simp [h]
  · next ne =>
    simp only [ne,iff_false,recur]
    cases c.locate z with
    | none => simp
    | some v => exact v.family.not_head v.col

theorem layout_start : c.layout 0 = .head := (c.layout_head _).mpr rfl

theorem layout_frame {z : ℤ} :
    c.layout z = .frame ↔ z ≠ 0 ∧ ∃ t : ℤ, z = t*c.width := by
  rw [layout]
  constructor
  · intro h
    split at h
    · contradiction
    · next ne =>
      refine ⟨ne,?_⟩
      simp only [recur] at h
      cases eq : c.locate z with
      | none => rw [eq] at h; contradiction
      | some v =>
        obtain ⟨a,i,t,hi⟩ := v
        rw [eq] at h
        obtain ⟨rfl,rfl⟩ := Aisle.frame_iff.mp (show a.tile i = .frame from h)
        exact ⟨t,(c.locate_eq.mp eq).symm.trans (c.first t)⟩
  · rintro ⟨ne,t,rfl⟩
    rw [if_neg ne,← c.first t,c.recur_at _ _ _ centre_col]
    exact Aisle.frame_iff.mpr ⟨rfl,rfl⟩

theorem at_frame {n : ℕ} (pos : 0 < n) : c.layout (c.baseAt n) = .frame := by
  rw [c.base_cast,c.layout_frame]
  exact ⟨(mul_pos (by exact_mod_cast pos) c.width_pos).ne',n,rfl⟩

theorem background_frame (t : ℤ) : c.background (t*c.width) = 0 := by
  rw [background,← c.first t,c.recur_at _ _ _ centre_col]
  simp [Aisle.base,Aisle.signalBit,lamp]

theorem cut_zero : c.layout.cut 0 = 0 := by
  rw [Gird.cut,c.layout_start,Tile.lead,digitAt]
  simp

theorem layout_repeats {z t : ℤ} (old : z ≠ 0) (fresh : z+t*c.width ≠ 0) :
    c.layout (z+t*c.width) = c.layout z := by
  rw [layout,if_neg fresh,c.periodic,layout,if_neg old]

theorem base_repeats (z t : ℤ) : c.background (z+t*c.width) = c.background z :=
  c.periodic _ _ z t

theorem background_bit (z : ℤ) : Bit (c.background z) := by
  rw [background,recur]
  cases c.locate z with
  | none => exact .inl rfl
  | some v => exact Aisle.base_bit v.family v.col

theorem tile_allowed (z : ℤ) : (c.layout z).Allowed (bare (c.background z)) := by
  by_cases hot : c.layout z = .button
  · have black : c.background z = 0 := by
      rw [layout] at hot
      split at hot
      · contradiction
      · rw [background,recur]
        rw [recur] at hot
        cases eq : c.locate z with
        | none => rfl
        | some v =>
          rw [eq] at hot
          obtain ⟨s,eq',_⟩ := Aisle.button_iff.mp (show v.family.tile v.col = .button from hot)
          simp [eq',Aisle.base]
    rw [hot,black]; exact ⟨rfl,rfl⟩
  · cases h : c.layout z <;> simp [Tile.Allowed,bare]
    exact (hot h).elim

end Angles

theorem Mounted.digits {c : Angles g target} {m : Rig} (a : Mounted c m) (n : ℕ) :
    digitAt (c.baseAt n) = (m.plate.frame*n:ℕ) := by
  rw [digitAt,c.base_cast,Nat.cast_mul,a.frame,digitAt]
  ring

theorem Mounted.finish_cut {c : Angles g target} {m : Rig} (a : Mounted c m) {n : ℕ}
    (pos : 0 < n) : c.layout.cut (c.baseAt n) = (m.plate.frame*n:ℕ)-1 := by
  rw [Gird.cut,c.at_frame pos,show Tile.frame.lead = 1 from rfl,a.digits,Nat.cast_one]

end

end Planar.Relay
