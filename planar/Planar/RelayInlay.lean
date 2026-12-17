import Planar.RelayCoffer

/-!
# Which protected region occupies each physical cell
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

namespace Aisle

/-- The only marker at column zero on the first signal track is
the final gate. Other pin columns get ordinary paired fields. -/
def tile (a : Aisle g target) (i : ℤ) : Tile :=
  match a with
  | .button s => if openAt s i then .button else .field
  | .track (.signal false) .main =>
    if i = 0 then .frame else if i ∈ pinset then .pair else .field
  | .track (.signal false) (.high _) => .pair
  | _ => .field

theorem not_head (a : Aisle g target) (i : ℤ) : a.tile i ≠ .head := by
  unfold tile
  split <;> simp <;> split_ifs <;> simp

theorem button_iff {a : Aisle g target} {i : ℤ} :
    a.tile i = .button ↔ ∃ s, a = .button s ∧ openAt s i := by
  cases a with
  | button s => simp [tile]
  | test => simp [tile]
  | track u d =>
    cases u with
    | challenge => simp [tile]
    | signal b =>
      cases b <;> cases d <;> simp [tile]
      split_ifs <;> simp

theorem frame_iff {a : Aisle g target} {i : ℤ} :
    a.tile i = .frame ↔ a = .track (.signal false) .main ∧ i = 0 := by
  cases a with
  | button => simp [tile]; split <;> simp
  | test => simp [tile]
  | track u d =>
    cases u with
    | challenge => simp [tile]
    | signal b =>
      cases b <;> cases d <;> simp [tile]
      by_cases h : i = 0
      · simp [h]
      · simp [h]; split <;> simp

end Aisle

namespace Angles

variable (c : Angles g target)

/-- First centre of any frame. -/
def baseAt (n : ℕ) := c.width.toNat*n

theorem base_cast (n : ℕ) : (c.baseAt n:ℤ) = n*c.width := by
  rw [baseAt,Nat.cast_mul,Int.toNat_of_nonneg c.width_pos.le,mul_comm]

theorem base_add (i j : ℕ) : c.baseAt (i+j) = c.baseAt i+c.baseAt j := Nat.mul_add ..

theorem first (t : ℤ) :
    c.atCell (.track (.signal false) .main) 0 t = t*c.width := by
  rw [atCell,c.origin,time,add_zero]

/-- A function of the periodic part of the address alone. -/
def recur {α : Type} (f : Aisle g target → ℤ → α) (outside : α) (z : ℤ) :=
  (c.locate z).elim outside (fun v => f v.family v.col)

theorem recur_at {α : Type} (f : Aisle g target → ℤ → α) (outside : α)
    (a : Aisle g target) {i : ℤ} (h : Narrow i) (t : ℤ) :
    c.recur f outside (c.atCell a i t) = f a i := by rw [recur,c.found a h]; rfl

theorem periodic {α : Type} (f : Aisle g target → ℤ → α) (outside : α) (z t : ℤ) :
    c.recur f outside (z+t*c.width) = c.recur f outside z := by
  cases eq : c.locate z with
  | some v =>
    obtain ⟨a,i,u,h⟩ := v
    have found : c.atCell a i u = z := c.locate_eq.mp eq
    have shift : c.atCell a i u + t*c.width = c.atCell a i (u+t) := by
      rw [atCell,atCell,time,time]; ring
    rw [← found,shift,c.recur_at _ _ _ h,c.recur_at _ _ _ h]
  | none =>
    have absent : c.locate (z+t*c.width) = none := by
      cases e : c.locate (z+t*c.width) with
      | none => rfl
      | some v =>
        obtain ⟨a,i,u,h⟩ := v
        have here : c.atCell a i u = z+t*c.width := c.locate_eq.mp e
        have shift : c.atCell a i (u-t) = z := by
          rw [atCell,time,sub_mul]
          rw [atCell,time] at here
          omega
        rw [← shift,c.found _ h] at eq
        contradiction
    simp [recur,absent,eq]

/-- A window at every centre. Unassigned centres are fixed zero
fields with the same guards as private tests. -/
def layout : Gird := fun z => if z = 0 then .head else c.recur Aisle.tile .field z

/-- Periodic background values at the centres. -/
def background := c.recur Aisle.base 0

theorem here (a : Aisle g target) {i : ℤ} (h : Narrow i) (t : ℤ) :
    c.layout (c.atCell a i t) =
      if c.atCell a i t = 0 then .head else a.tile i := by
  rw [layout,c.recur_at _ _ _ h]

end Angles

end

end Planar.Relay
