import Planar.RelayTall

/-!
# The background and the slow part of the display
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

namespace Aisle

/-- Signal background: the gate correction subtracts one at −1.
The launch test and the comparison at zero have unequal copies. -/
def signalBit (b : Bool) (i : ℤ) :=
  lamp (i = -1 ∨ (i = 0 ∨ i = 1) ∧ b = true)

/-- Challenge background. A possible negative spill lands at 7. -/
def checkBit (b : Bool) (i : ℤ) := lamp (i = 7 ∨ i = 0 ∧ b = true)

/-- The socket field records no output. Its guard and twenty
writable digits are separate from the field values. -/
def base (a : Aisle g target) (i : ℤ) : ℤ :=
  match a with
  | .button _ => 0
  | .test f d => Trial.cushion f i d
  | .track (.signal b) .main => signalBit b i
  | .track (.challenge b) .main => checkBit b i
  | .track (.signal _) (.high _) => lamp (trainCoeff i = -1)
  | .track (.challenge _) (.high s) => lamp (s.2 = true)
  | .track _ d => d.catchBit

theorem base_bit (a : Aisle g target) (i : ℤ) : Bit (a.base i) := by
  cases a with
  | button => exact .inl rfl
  | test => exact Trial.cushion_bit ..
  | track u d =>
    cases d with
    | main | high => cases u <;> exact lamp.bit _
    | _ => cases u <;> exact lamp.bit _

end Aisle

namespace Plan

variable (p : Plan g target)

/-- The two copies of the subtraction at column −1. -/
def debit (i t : ℤ) := lamp (i = -1 ∧ t = p.extent-Pace.J)

/-- Contributions outside the fast taps, counting both prompt
challenges with the slow terms. The end marker is counted separately. -/
def slow (a : Aisle g target) (i t : ℤ) : ℤ :=
  match a with
  | .track (.signal _) .main =>
      p.stash .signal i t - p.earn .signal i t - p.debit i t
  | .track (.challenge _) .main =>
      p.stash .before i t - p.earn .before i t +
        (p.stash .after i t - p.earn .after i t) + p.headwind i t
  | .track (.signal _) (.high s) => p.chirp s i t
  | .track (.challenge _) (.high s) => p.streak s i t
  | _ => 0

/-- The field contribution above the periodic background. -/
def ink (a : Aisle g target) (i t : ℤ) := p.grid.splash a i t + p.slow a i t

/-- Every visible field, including the two comparison bits. -/
def field (a : Aisle g target) (i t : ℤ) := a.base i + p.ink a i t

/-- The marker just before a field. -/
def flag (a : Aisle g target) (i t : ℤ) : ℤ :=
  match a with
  | .track (.signal false) .main => p.grid none i (t-Pace.H)
  | .track (.signal false) (.high s) => p.grid (some s) i (t-Pace.H)
  | _ => 0

theorem flag_bit (a : Aisle g target) (i t : ℤ) : Bit (p.flag a i t) := by
  cases a with
  | button | test => exact .inl rfl
  | track u d =>
    cases u with
    | challenge => exact .inl rfl
    | signal b =>
      cases b with
      | true => exact .inl rfl
      | false =>
        cases d with
        | main | high => rw [flag]; exact p.switched.bit ..
        | _ => exact .inl rfl

theorem gate (t : ℤ) :
    p.flag (.track (.signal false) .main) 0 t = lamp (t = p.extent) := by
  simp [flag,grid,pin_zero,Trigger.EndPin]

theorem signal (high : 180*beat ≤ target) (b : Bool) (i t : ℤ) :
    p.ink (.track (.signal b) .main) i t = p.stash .signal i t - p.debit i t := by
  rw [ink,Grid.main_signal,p.tax_signal high,slow]
  abel

theorem challenge_ink (high : 180*beat ≤ target) (b : Bool) (i t : ℤ) :
    p.ink (.track (.challenge b) .main) i t =
    p.stash .before i t + p.stash .after i t + p.spill i t := by
  rw [ink,Grid.main_challenge,p.tax_challenge high,slow,← p.toll high b]
  abel

end Plan

end

end Planar.Relay
