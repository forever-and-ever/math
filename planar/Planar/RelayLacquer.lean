import Planar.RelayTile

/-!
# Value of a protected region above its background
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

/-- Price of the twenty leading ones. -/
def hood (q : ℚ) := pack q (List.replicate 20 1) 0

/-- Background with no markers or optional writes. -/
def bare (b : ℤ) : Tint := ⟨false,0,b⟩

/-- Scaled difference at a cell centre. The marker lies one digit
earlier; the button activates the whole hood. -/
def Tint.value (v : Tint) (m : Rig) (b : ℤ) :=
  hood m.q * lamp (v.press = true) + ((v.ink:ℚ)-b) + m.r⁻¹*v.marker

namespace Tile

variable (m : Rig) (k : Tile) (v : Tint) (b : ℤ)

theorem press (ok : k.Allowed v) :
    (if (k.read v).active then m.r else 0) =
      m.r^k.lead * ((lamp (k = .frame) : ℚ) + lamp (v.press = true)) := by
  cases k <;> cases v <;> simp [Allowed] at ok <;>
    simp [read,lead,Atom.active,lamp,ok]

theorem extend (q : ℚ) (ds : List ℤ) (y : ℚ) :
    pack q ds y = pack q ds 0 + (q^7)^ds.length*y := by
  simpa only [zero_add] using HeptagonalRelay.Plate.Ready.pack_shift q 0 y ds

private theorem hood_value (q : ℚ) (y : ℚ) :
    pack q (List.replicate 20 1 ++ [1]) y =
      pack q (List.replicate 20 0 ++ [1]) y + hood q := by
  rw [pack_append,pack_append,pack_zero,extend,List.length_replicate,hood,add_comm]

theorem settle (ok : k.Allowed v) (bg : k.Allowed (bare b)) (y : ℚ) :
    pack m.q (k.read v).settled y =
      pack m.q (k.read (bare b)).settled y + m.r^k.lead*v.value m b := by
  obtain ⟨hot,e,f⟩ := v
  cases k with
  | button =>
    obtain ⟨rfl,rfl⟩ := ok
    have zero : b = 0 := bg.2
    subst b
    cases hot
    · simp [Tint.value,lead,lamp,bare]
    · change pack m.q (0::(List.replicate 20 1 ++ [1])) y =
        pack m.q (0::(List.replicate 20 0 ++ [1])) y + _
      rw [pack,pack,hood_value]
      simp [Tint.value,lead,lamp,Rig.r]
      ring
  | pair =>
    have off : hot = false := ok
    subst hot
    change pack m.q [0,e,f,1] y = pack m.q [0,0,b,1] y + _
    simp only [pack,Int.cast_zero,lead,Tint.value,lamp,Bool.false_eq_true,if_false,
      mul_zero,zero_add,pow_two]
    rw [← Rig.r]
    linear_combination -(m.r*(e:ℚ)) * mul_inv_cancel₀ m.r_ne
  | head | frame | field =>
    obtain ⟨rfl,rfl⟩ := ok
    simp only [read,Atom.settled,Atom.raw,lead,bare,Tint.value,lamp,Bool.false_eq_true,
      if_false,Int.cast_zero,mul_zero,add_zero,zero_add,pow_one,pow_zero,one_mul,
      sub_add_cancel,filled]
    simp only [pack,Int.cast_zero,Rig.r]
    ring

end Tile

end

end Planar.Relay
