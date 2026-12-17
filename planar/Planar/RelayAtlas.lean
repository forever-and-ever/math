import Planar.RelayContrast

/-!
# Unique decoding of a physical cell
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

/-- The range of columns separated by the angular construction. -/
def Narrow (i : ℤ) := -300 ≤ i ∧ i ≤ 300

/-- A family, column and nominal frame. -/
structure Address (g : Scale) (target : ℕ) where
  /-- Family of offsets. -/
  family : Aisle g target
  /-- Column relative to its undisplaced offset. -/
  col : ℤ
  /-- The nominal frame, not rounded after applying offsets. -/
  row : ℤ
  inside : Narrow col

/-- Integers on the families of cells, before physical placement. -/
abbrev Sheet (g : Scale) (target : ℕ) := Aisle g target → ℤ → ℤ → ℤ

namespace Angles

variable (c : Angles g target)

/-- A physical coordinate in units of one cell. -/
def atCell (a : Aisle g target) (i t : ℤ) := c.time t (c.place a i)

/-- The socket at one possible site. -/
def socket (s : Site g target) (i t : ℤ) := c.atCell (.button s) i t

theorem unique {a b : Aisle g target} {i j t u : ℤ} (hi : Narrow i) (hj : Narrow j)
    (same : c.atCell a i t = c.atCell b j u) : a = b ∧ i = j ∧ t = u := by
  have eq := congrArg (· % c.width) same
  simp only [atCell,time,Int.mul_add_emod_self_right] at eq
  obtain ⟨rfl,rfl⟩ := c.injective hi.1 hi.2 hj.1 hj.2 eq
  exact ⟨rfl,rfl,mul_right_cancel₀ c.width_pos.ne' (add_right_cancel same)⟩

/-- Embedding of legal coordinates into the physical line. -/
def stamp (v : Address g target) := c.atCell v.family v.col v.row

theorem stamp_inj : Function.Injective c.stamp := by
  rintro ⟨a,i,t,hi⟩ ⟨b,j,u,hj⟩ eq
  obtain ⟨rfl,rfl,rfl⟩ := c.unique hi hj eq
  rfl

/-- Decode the physical line, with gaps between the used phases. -/
def locate (z : ℤ) := Function.partialInv c.stamp z

theorem locate_eq {z : ℤ} {v : Address g target} :
    c.locate z = some v ↔ c.stamp v = z := by
  exact c.stamp_inj.isPartialInv v z

theorem found (a : Aisle g target) {i : ℤ} (hi : Narrow i) (t : ℤ) :
    c.locate (c.atCell a i t) = some ⟨a,i,t,hi⟩ := (c.locate_eq).mpr rfl

/-- Lay down a sheet, zero elsewhere. -/
def lay (f : Sheet g target) (z : ℤ) :=
  (c.locate z).elim 0 (fun v => f v.family v.col v.row)

theorem read (f : Sheet g target) (a : Aisle g target) {i : ℤ} (h : Narrow i) (t : ℤ) :
    c.lay f (c.atCell a i t) = f a i t := by rw [lay,c.found a h]; rfl

theorem recover {f : Sheet g target} {z : ℤ} (nz : c.lay f z ≠ 0) :
    ∃ (a : Aisle g target) (i t : ℤ), Narrow i ∧ c.atCell a i t = z ∧ f a i t ≠ 0 := by
  rw [lay] at nz
  cases eq : c.locate z with
  | none => simp [eq] at nz
  | some v =>
    rw [eq] at nz
    exact ⟨v.family,v.col,v.row,v.inside,c.locate_eq.mp eq,nz⟩

theorem lay_add (f k : Sheet g target) (z : ℤ) :
    c.lay (f+k) z = c.lay f z + c.lay k z := by
  simp only [lay]
  cases c.locate z <;> simp

theorem lay_sub (f k : Sheet g target) (z : ℤ) :
    c.lay (f-k) z = c.lay f z - c.lay k z := by
  simp only [lay]
  cases c.locate z <;> simp

end Angles

end

end Planar.Relay
