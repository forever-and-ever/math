import Planar.RelayEpitome

/-!
# One protected window per cell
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

/-- Positions of the writable region, field and marker relative
to the cell's centre. Only the first cell omits the lead-in. -/
inductive Tile
  | head
  | frame
  | button
  | pair
  | field
  deriving DecidableEq

/-- Proposed values after settling the writes. -/
structure Tint where
  /-- At a button: the decision to write. -/
  press : Bool
  /-- At a pair: the marker immediately before the centre. -/
  marker : ℤ
  /-- Except at a button: the value at the centre. -/
  ink : ℤ

namespace Tile

/-- Digits before the centre. -/
def lead : Tile → ℕ
  | .head => 0
  | .pair => 2
  | _ => 1

/-- Length of the atom alone. -/
def span : Tile → ℕ
  | .head => 21
  | .frame | .button => 22
  | .pair => 4
  | .field => 3

/-- The frame term is raw, before the compulsory write. -/
def read (k : Tile) (v : Tint) : Atom :=
  match k with
  | .head => .first v.ink
  | .frame => .frame (v.ink-1)
  | .button => .button v.press
  | .pair => .pair v.marker v.ink
  | .field => .field v.ink

/-- Unused components must be zero. A one at a frame marker
is the gate and has no following frame in this display. -/
def Allowed (k : Tile) (v : Tint) : Prop :=
  match k with
  | .button => v.marker = 0 ∧ v.ink = 0
  | .pair => v.press = false
  | _ => v.press = false ∧ v.marker = 0

/-- Number of spacer digits beyond the compulsory five. -/
def pad (k next : Tile) := stride+k.lead-next.lead-k.span-5

/-- A whole protected region up to the next one. -/
def window (k next : Tile) (v : Tint) : Window := (k.read v,k.pad next)

variable (k next : Tile) (v : Tint)

theorem lead_cap : k.lead ≤ 2 := by cases k <;> decide

theorem raw : (k.read v).raw.length = k.span := by cases k <;> rfl

theorem cost : k.span + (k.pad next + 5) + next.lead = stride+k.lead := by
  have a := lead_cap next
  have b : k.span ≤ 22 := by cases k <;> decide
  rw [pad,stride]
  omega

theorem size : (k.read v).raw.length + (k.pad next+5) + next.lead = stride+k.lead := by
  rw [raw,cost]

theorem inner (ok : k ≠ .head) : (k.read v).Interior := by
  cases k with
  | head => contradiction
  | _ => trivial

theorem flip {b : Bool} (h : k.read v = .button b) : k = .button ∧ v.press = b := by
  cases k <;> simp [read] at h ⊢
  exact h

theorem passing (bits : Bit v.ink) : (k.read v).Pass := by
  cases k with
  | field | head => exact bits
  | frame =>
    change Bit (v.ink-1+1)
    rwa [sub_add_cancel]
  | _ => trivial

theorem learn (h : (k.read v).Pass) (visible : k ≠ .pair ∧ k ≠ .button) : Bit v.ink := by
  cases k with
  | field | head => exact h
  | frame =>
    change Bit (v.ink-1+1) at h
    rwa [sub_add_cancel] at h
  | button => exact (visible.2 rfl).elim
  | pair => exact (visible.1 rfl).elim

theorem sized {m : Rig} (space : Room m) (bits : Bit v.ink) (mark : Bit v.marker) :
    Atom.Sized m (k.read v) := by
  cases k with
  | button => trivial
  | head | field => exact space.bit bits
  | frame =>
    change Fits m (v.ink-1)
    rcases bits with zero|one
    · rw [zero,zero_sub]; exact space.minimum
    · rw [one,sub_self]; exact space.bit (.inl rfl)
  | pair => simpa [read,Atom.Sized,Binary,Bit] using And.intro mark bits

end Tile

end

end Planar.Relay
