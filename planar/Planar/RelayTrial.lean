import Planar.RelayExtend

/-!
# The private fields

Every equality has two independent phases. Leave just one phase
for a capacity test. Shifted echoes of a test can have an exposed
end of known sign; the background is set separately for these.
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

/-- A private output for each constraint. -/
inductive Trial (g : Scale) (target : ℕ)
  | count
  | clash
  | copy (s : Copy g target)
  | net (v : Plan.Card g target)
  | chain (w : Wire g target)
  | pin (v : Post)
  deriving Fintype

namespace Trial

variable {g : Scale} {target : ℕ} {x : Grid g target}

/-- Only the two capacity checks have no duplicate field. -/
def double : Trial g target → Bool
  | .count | .clash => false
  | _ => true

/-- One entry for each required phase. -/
abbrev Field (g : Scale) (target : ℕ) :=
  {v : Trial g target × Bool // v.2 = true → v.1.double = true}

/-- The low field exists in every case. -/
def low (u : Trial g target) : Field g target := ⟨(u,false),by simp⟩

/-- A second field with a different background for enforcing equality. -/
def high (u : Trial g target) (h : u.double = true) : Field g target :=
  ⟨(u,true),fun _ => h⟩

/-- Raw signed sum, before adding the backing bit. -/
def read (x : Grid g target) (i t : ℤ) : Trial g target → ℤ
  | .count => x.total i t
  | .clash => x.clash i t
  | .copy s => x.link s.val i t
  | .net v => x.net v i t
  | .chain w => x.chain w i t
  | .pin v => x.verify v i t

/-- Backing bit on a field and all its shifts. -/
def bed (i : ℤ) (r : Bool) : Trial g target → ℤ
  | .count => 0
  | .clash => lamp (i ≠ 0)
  | .pin _ => lamp (i = 0 ∧ r = true)
  | .chain _ => lamp (i = 6 ∨ (i ≠ -1 ∧ r = true))
  | .copy _ | .net _ => lamp (r = true)

/-- The test value after including the background. -/
def value (x : Grid g target) (f : Field g target) (i t : ℤ) :=
  bed i f.val.2 f.val.1 + read x i t f.val.1

theorem backing (i : ℤ) (r : Bool) (u : Trial g target) : Bit (bed i r u) := by
  cases u with
  | count => exact .inl rfl
  | _ => exact lamp.bit _

/-- Every column at which a check is actually needed. -/
def Pass (x : Grid g target) (t : ℤ) :=
  ∀ (f : Field g target) (i : ℤ), 0 ≤ i → i ≤ 6 → Bit (value x f i t)

variable {t : ℤ}

theorem Pass.equal (h : Pass x t) (u : Trial g target) (twice : u.double = true)
    (i : ℤ) (lo : 0 ≤ i) (hi : i ≤ 6) (l : bed i false u = 0) (r : bed i true u = 1) :
    read x i t u = 0 := by
  have left : Bit (bed i false u + read x i t u) := h (low u) i lo hi
  have right : Bit (bed i true u + read x i t u) := h (high u twice) i lo hi
  rw [l,zero_add] at left
  rw [r] at right
  exact Trigger.equal left right

theorem Pass.tie (h : Pass x t) (safe : Switched x) : x.Tied t := by
  have one : Bit (0 + x.total 0 t) := h (low .count) 0 le_rfl (by decide)
  refine ⟨safe,by rwa [zero_add] at one,fun s i lo hi => ?_⟩
  exact h.equal (.copy s) rfl i lo hi (by simp [bed,lamp]) (by simp [bed,lamp])

theorem Pass.checked (h : Pass x t) (safe : Switched x) (check : x.check t = 0) :
    x.Checked t where
  tied := h.tie safe
  balance v := h.equal (.net v) rfl 0 le_rfl (by decide)
    (by simp [bed,lamp]) (by simp [bed,lamp])
  next w i lo hi := h.equal (.chain w) rfl i lo hi.le
    (by simp [bed,lamp]; omega) (by simp [bed,lamp]; omega)
  posts v := h.equal (.pin v) rfl 0 le_rfl (by decide)
    (by simp [bed,lamp]) (by simp [bed,lamp])
  challenge := check
  space := by
    have one : Bit (lamp ((0:ℤ) ≠ 0) + x.clash 0 t) := h (low .clash) 0 le_rfl (by decide)
    simpa [lamp] using one

end Trial
end

end Planar.Relay
