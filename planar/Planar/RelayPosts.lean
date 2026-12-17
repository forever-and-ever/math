import Planar.RelayColumns

/-!
# Nonzero pin positions

The disjointness test is for the union of pin columns, not for one
packet at a time. Both signs of the seven-column spill are absent.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale MatrixMortality ReturnHinge HeptagonalRelay

/-- All pin columns, including the special end pin at zero. -/
def pinset : Finset ℤ :=
  {-14,-13,-12,-9,-8,-4,-3,0,2,5,6,8,14,16,17,18,19,20,22,30,33}

/-- Nonzero pins have individual prediction tests. -/
abbrev Post := ↥(pinset.erase 0)

namespace Post

theorem mem (v : Post) : (v:ℤ) ∈ pinset := (Finset.mem_erase.mp v.property).2

theorem nz (v : Post) : (v:ℤ) ≠ 0 := (Finset.mem_erase.mp v.property).1

theorem distinct {x y : ℤ} (a : x ∈ pinset) (b : y ∈ pinset) : x+7 ≠ y := by
  have ok : ∀ i ∈ pinset, i+7 ∉ pinset := by decide +kernel
  exact fun eq => ok x a (eq.symm ▸ b)

theorem range {x : ℤ} (a : x ∈ pinset) :
    (-14 ≤ x ∧ x ≤ -3) ∨ x = 0 ∨ (2 ≤ x ∧ x ≤ 33) := by
  have ok : ∀ i ∈ pinset, (-14 ≤ i ∧ i ≤ -3) ∨ i = 0 ∨ (2 ≤ i ∧ i ≤ 33) := by
    decide +kernel
  exact ok x a

theorem bounds (v : Post) :
    (-14 ≤ (v:ℤ) ∧ (v:ℤ) ≤ -3) ∨ (2 ≤ (v:ℤ) ∧ (v:ℤ) ≤ 33) :=
  (range v.mem).imp_right fun h => h.resolve_left v.nz

theorem slots (a : Packet) :
    a.pins.Nodup ∧ ∀ i ∈ a.pins, i ∈ pinset.erase 0 ∧ (Opening a = true ↔ 0 < i) := by
  cases a <;> decide +kernel

end Post

namespace Pace

variable {a : Packet} {t z i : ℤ}

/-- Start relative to the corresponding packet time. -/
def place (i : ℤ) := -H+i*J

theorem pin_bounds (mem : i ∈ a.pins) :
    (Opening a = true ∧ 2 ≤ i ∧ i ≤ 33) ∨
    (Opening a = false ∧ -14 ≤ i ∧ i ≤ -3) := by
  obtain ⟨ok,up⟩ := (Post.slots a).2 i mem
  have cover : (-14 ≤ i ∧ i ≤ -3) ∨ (2 ≤ i ∧ i ≤ 33) :=
    Post.bounds ⟨i,ok⟩
  rcases cover with left|right
  · exact .inr ⟨Bool.eq_false_iff.mpr (mt up.mp (by omega)),left⟩
  · exact .inl ⟨up.mpr (by omega),right⟩

theorem Window.pin (w : Window a t z) (mem : i ∈ a.pins) :
    0 ≤ t+place i ∧ t+place i+H+100 ≤ z := by
  obtain ⟨first,last,cutoff,long⟩ := w
  have room := order
  have values := margins
  have nonneg : 0 ≤ t := by rcases first with ⟨_,eq⟩ | ⟨_,lo⟩ <;> omega
  have size : H ≤ 2*J := by decide
  unfold place
  rcases pin_bounds mem with ⟨up,lo,hi⟩|⟨down,lo,hi⟩
  · have beginAt := cutoff.mp up
    have left := scale lo
    have right := scale hi
    omega
  · have endAt := mt cutoff.mpr (Bool.eq_false_iff.mp down)
    have left := scale lo
    have right := scale hi
    omega

theorem Window.marker (w : Window a t z) (mem : i ∈ a.pins) :
    2 ≤ t+i*J ∧ t+i*J+2 ≤ z := by
  have size := w.pin mem
  have pos := high
  unfold place at size
  omega

end Pace

end Planar.Relay
