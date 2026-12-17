import Planar.RelayBulb

/-!
# Boolean variables and the intended firing pattern

Each pair has a driver. The two sources of a primary and its
auxiliary tap have the same driver but lie on different pairs.
The pin sites share one phase, with distinct column indices.
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

instance (g : Scale) (n : ℕ) : Fintype (Plan.Record g n) :=
  letI : Fintype (Plan.Card g n) := inferInstance
  Fintype.ofInjective (fun e : Plan.Record g n => e.val) Subtype.val_injective

/-- A Boolean variable with a pair of sites. -/
inductive Wire (g : Scale) (target : ℕ)
  | edge (e : Plan.Record g target)
  | probe (r : Trigger) (second : Bool)
  | send (x : Tap) (aux : Bool)
  deriving Fintype

/-- The second member of a pair is late in the frame. -/
abbrev Slot (g : Scale) (target : ℕ) := Wire g target × Bool

/-- Each ordinary slot, or the common phase of the pins. -/
abbrev Site (g : Scale) (target : ℕ) := Option (Slot g target)

/-- A choice even for the provisional or unchecked sites.
The arguments are site, column and frame. -/
abbrev Grid (g : Scale) (target : ℕ) := Site g target → ℤ → ℤ → ℤ

variable {g : Scale} {target : ℕ} {p : Plan g target} {i j t : ℤ}

/-- The graph projection for every variable. -/
def Wire.driver : Wire g target → Driver g target
  | .edge e => {e}
  | .probe r b => r.driver b
  | .send x _ => (Tap.aim g target x).driver

/-- First member of the pair representing a particular edge. -/
def master (e : Plan.Record g target) : Slot g target := (.edge e,false)

/-- Change sides without changing the bit. -/
def mate (s : Slot g target) : Slot g target := (s.1,!s.2)

/-- The available columns. There is one button at each such position. -/
def openAt (s : Site g target) (i : ℤ) : Prop :=
  match s with
  | none => i ∈ pinset
  | some _ => 0 ≤ i ∧ i ≤ 6

/-- The minimum requirements on a provisional choice. -/
structure Switched (x : Grid g target) : Prop where
  bit : ∀ s i t, Bit (x s i t)
  off : ∀ s i t, ¬openAt s i → x s i t = 0

/-- An ordinary variable and its six delayed copies. -/
def Plan.train (p : Plan g target) (v : Wire g target) (i t : ℤ) :=
  0 ≤ i ∧ i ≤ 6 ∧ p.Sends v.driver (t-i*Pace.J)

/-- An individual pin, with the end pin counted separately. -/
def Plan.pin (p : Plan g target) (i t : ℤ) :=
  (i = 0 ∧ Trigger.EndPin p t) ∨
    ∃ v : Post, i = v ∧ Trigger.On p (.report v) t

/-- Complete intended set of activations. -/
def Plan.grid (p : Plan g target) : Grid g target
  | none, i, t => lamp (p.pin i t)
  | some s, i, t => lamp (p.train s.1 i t)

theorem Plan.pin_zero : p.pin 0 t ↔ Trigger.EndPin p t := by
  rw [pin]
  exact ⟨fun h => h.elim And.right (fun ⟨v,h,_⟩ => (v.nz h.symm).elim),
    fun h => .inl ⟨rfl,h⟩⟩

theorem Plan.pin_at (v : Post) :
    p.pin v t ↔ Trigger.On p (.report v) t := by
  constructor
  · rintro (⟨eq,_⟩|⟨w,eq,here⟩)
    · exact (v.nz eq).elim
    · rw [Subtype.ext eq]
      exact here
  · exact fun h => .inr ⟨v,rfl,h⟩

theorem Plan.switched (p : Plan g target) : Switched p.grid where
  bit s i t := by cases s <;> exact lamp.bit _
  off s i t no := by
    cases s with
    | some z => exact lamp.dark fun h => no ⟨h.1,h.2.1⟩
    | none =>
      refine lamp.dark ?_
      rintro (⟨rfl,_⟩ | ⟨v,rfl,_⟩)
      · exact no (show (0:ℤ) ∈ pinset by decide)
      · exact no v.mem

theorem Plan.range (high : 180*beat ≤ target) {s : Site g target}
    (lit : p.grid s i t ≠ 0) :
    0 ≤ t ∧ t+Pace.H ≤ p.extent ∧
      (s = none ∧ i = 0 ∨ t+Pace.H+100 ≤ p.extent) := by
  cases s with
  | none =>
    have pin : p.pin i t := Classical.byContradiction fun no => lit (lamp.dark no)
    rcases pin with ⟨rfl,atEnd⟩ | ⟨v,rfl,here⟩
    · exact ⟨(Trigger.end_range high atEnd).1,le_of_eq atEnd,.inl ⟨rfl,rfl⟩⟩
    · have gap := Trigger.pin_range high here
      exact ⟨gap.1,by omega,.inr gap.2⟩
  | some z =>
    have active : p.train z.1 i t := Classical.byContradiction fun no => lit (lamp.dark no)
    obtain ⟨lo,hi,here⟩ := active
    have gap := Pace.ordinary here.active lo hi
    exact ⟨by omega,by omega,.inr (by omega)⟩

theorem Plan.dark (p : Plan g target) (high : 180*beat ≤ target) (s : Site g target)
    (i t : ℤ) (neg : t < 0) : p.grid s i t = 0 :=
  Classical.byContradiction fun h => (neg.not_ge (Plan.range high h).1)

end

end Planar.Relay
