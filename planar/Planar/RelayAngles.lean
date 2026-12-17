import Planar.RelayAisle

/-!
# Clearing the offsets

The units of the compass are whole cells. Each offset is within
one millionth of its specified location. Column zero of the first
signal is exactly on the frame boundary.
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

/-- Site, track, and the single small column displacement. -/
abbrev Hue (g : Scale) (target : ℕ) := Option (Site g target ⊕ Axis g target)

variable {g : Scale} {target : ℕ}

/-- Coarse positions in units of one millionth of a frame. -/
def dialMark : Hue g target → ℤ
  | none => 0
  | some (.inl none) => 150000
  | some (.inl (some (_,false))) => 50000
  | some (.inl (some (_,true))) => 480000
  | some (.inr (.inl (.signal _))) => 20000
  | some (.inr (.inl (.challenge _))) => 250000
  | some (.inr (.inr _)) => 800000

/-- A specific integral choice of angles. -/
abbrev Angles (g : Scale) (target : ℕ) := Compass (dialMark (g := g) (target := target))

theorem angles (g : Scale) (target : ℕ) : Nonempty (Angles g target) :=
  Compass.provide _

namespace Aisle

/-- Subtract the base of the zero signal from the alphabet: its
coefficient is omitted even when it is the designated rail. -/
def bearing (a : Aisle g target) (u : Axis g target) : ℤ :=
  if a.rail = .inl (.signal false) then 0 else unitAt a.rail u

theorem rail_eq {a b : Aisle g target} (h : a.bearing = b.bearing) : a.rail = b.rail := by
  by_cases az : a.rail = .inl (.signal false)
  · by_contra other
    have bz : b.rail ≠ .inl (.signal false) := fun z => other (az.trans z.symm)
    have eq := congrFun h b.rail
    simp [bearing,az,bz,unitAt] at eq
  · by_cases bz : b.rail = .inl (.signal false)
    · have eq := congrFun h a.rail
      simp [bearing,az,bz,unitAt] at eq
    · refine unitAt_injective ?_
      funext u
      simpa [bearing,az,bz] using congrFun h u

/-- Full integer signature, including the small column component. -/
def pattern (a : Aisle g target) (i : ℤ) : Hue g target → ℤ
  | none => i
  | some (.inl s) => a.sites s
  | some (.inr u) => a.bearing u

theorem recover {a b : Aisle g target} {i j : ℤ} (same : a.pattern i = b.pattern j) :
    a = b ∧ i = j :=
  ⟨split (funext fun s => congrFun same (some (.inl s)))
    (rail_eq (funext fun u => congrFun same (some (.inr u)))),congrFun same none⟩

theorem cap (a : Aisle g target) {i : ℤ} (lo : -300 ≤ i) (hi : i ≤ 300) (v : Hue g target) :
    -300 ≤ a.pattern i v ∧ a.pattern i v ≤ 300 := by
  rcases v with _|(s|u)
  · exact ⟨lo,hi⟩
  · have := a.bounded s
    rw [pattern]; omega
  · simp only [pattern,bearing,unitAt]
    split_ifs <;> omega

end Aisle

namespace Angles

variable (c : Angles g target)

/-- Number of cells in a frame. -/
def width := 1000000*c.unit

/-- The additional cells after the whole frames of J. -/
def offset := c.pos none

/-- One ordinary or pin offset. -/
def site (s : Site g target) := c.pos (some (.inl s))

/-- Offset in cells on a signal or challenge track. -/
def stripe (u : Stripe) :=
  if u = .signal false then 0 else c.pos (some (.inr (.inl u)))

/-- Output of a private test. -/
def privateAt (f : Trial.Field g target) := c.pos (some (.inr (.inr f)))

/-- Integer offset relative to a nominal frame, before reduction. -/
def place (a : Aisle g target) (i : ℤ) := ∑ v, a.pattern i v * c.pos v

theorem width_pos : 0 < c.width := by
  have size := c.size
  rw [width]
  omega

theorem injective {a b : Aisle g target} {i j : ℤ} (lo : -300 ≤ i) (hi : i ≤ 300)
    (lo' : -300 ≤ j) (hi' : j ≤ 300)
    (eq : c.place a i % c.width = c.place b j % c.width) : a = b ∧ i = j := by
  have same := Int.modEq_iff_dvd.mp (show c.place a i ≡ c.place b j [ZMOD c.width] from eq)
  have small (v : Hue g target) : -600 ≤ b.pattern j v - a.pattern i v ∧
      b.pattern j v - a.pattern i v ≤ 600 := by
    have := a.cap lo hi v
    have := b.cap lo' hi' v
    omega
  have hit : c.unit ∣ ∑ v, (b.pattern j v - a.pattern i v)*c.pos v := by
    simp only [sub_mul,Finset.sum_sub_distrib]
    exact (dvd_mul_left _ _).trans same
  have zero := c.apart (fun v => b.pattern j v - a.pattern i v) small hit
  exact Aisle.recover (funext fun v => (sub_eq_zero.mp (zero v)).symm)

end Angles
end

end Planar.Relay
