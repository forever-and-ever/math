import Planar.RelayTender

/-!
# Integer lists for the signed fast mask and the bed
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

theorem size_digit {z : ℤ} (pos : 0 < z) : 256 ≤ digitAt z := by
  simp only [digitAt,stride,Nat.cast_ofNat]; omega

theorem digit_cast {z : ℤ} (pos : 0 < z) :
    ((digitAt z).toNat:ℤ) = digitAt z := Int.toNat_of_nonneg (by have := size_digit pos; omega)

namespace Angles

variable (c : Angles g target)

theorem echo_pos : 0 < c.echo := by have := c.size; have := c.signal; omega

theorem query_pos (b : Bool) : 0 < c.query b := by
  have := c.size
  have := c.challenge b
  omega

theorem step_bound : (digitAt c.pitch).toNat+25 ≤ (digitAt c.lag).toNat := by
  have gap := c.enough
  simp only [digitAt,stride,Nat.cast_ofNat]
  omega

theorem clear_grid : ¬2*(digitAt c.width).toNat ∣ (digitAt c.pitch).toNat := by
  intro bad
  have h : (digitAt c.width).toNat ∣ (digitAt c.pitch).toNat :=
    (dvd_mul_left ..).trans bad
  have d := Int.ofNat_dvd.mpr h
  rw [digit_cast c.width_pos,digit_cast c.enough.1,digitAt,digitAt] at d
  obtain ⟨k,line⟩ := d
  rw [mul_assoc] at line
  exact c.not_on_frame ⟨k,mul_left_cancel₀ (show (stride:ℤ) ≠ 0 by decide) line⟩

/-- Digits after the fixed twenty ones and five zeros. -/
def blanks := (digitAt c.lag).toNat - 25

theorem tap_range (j : Jet g target) :
    25 ≤ digitAt (c.tap j) ∧ digitAt (c.tap j) < 25+(c.blanks:ℤ) := by
  have h := c.bounds j
  simp only [blanks,digitAt,stride,Nat.cast_ofNat]
  omega

/-- Every unit contributes, even if two delays agree. -/
def taps :=
  List.ofFn (fun i : Fin c.blanks =>
    ∑ j : Jet g target, if digitAt (c.tap j) = 25+i then Jet.sign j else 0)

/-- An integer drawing, independent of the radix, using the exact
placement of the taps and the packed periodic background. -/
def drawing : Drawing where
  frame := (digitAt c.width).toNat
  pitch := (digitAt c.pitch).toNat
  echo := (digitAt c.echo).toNat
  left := (digitAt (c.query false)).toNat
  right := (digitAt (c.query true)).toNat
  lag := (digitAt c.lag).toNat
  taps := c.taps
  bed := c.cloth.drop 2
  length := by have := size_digit c.width_pos; omega
  phase := by have := size_digit c.enough.1; omega
  twin := by have := size_digit c.echo_pos; omega
  first := by have := size_digit (c.query_pos false); omega
  second := by have := size_digit (c.query_pos true); omega
  clearance := c.step_bound
  offGrid := c.clear_grid

end Angles

namespace Drawing.Built

variable {B : ℕ} {c : Angles g target} {m : Rig} (h : c.drawing.Built B m)
include h

theorem mounted : Mounted c m := by
  have eq := h.identity
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [eq]; exact digit_cast c.width_pos
  · rw [eq]; exact digit_cast c.enough.1
  · rw [eq]; exact digit_cast c.echo_pos
  · rw [eq]; exact digit_cast (c.query_pos false)
  · rw [eq]; exact digit_cast (c.query_pos true)
  · rw [eq]; exact digit_cast c.lag_pos

theorem background : m.plate.bed = pack m.q c.cloth 0 := by
  obtain ⟨ds,eq⟩ := c.cloth_starts
  rw [h.identity]
  change m.q^7 + (m.q^7)^2 * pack m.q (c.cloth.drop 2) 0 = _
  rw [eq]
  change _ + _ * pack m.q ds 0 = pack m.q (0::1::ds) 0
  rw [pack,pack,Int.cast_zero,Int.cast_one]
  ring

end Drawing.Built

end

end Planar.Relay
