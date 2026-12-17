import Planar.RelayHue

/-!
# No overdrawn fields in any legal plan
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

namespace Plan

variable (p : Plan g target)

theorem signal_bit (high : 180*beat ≤ target) (b : Bool) (i t : ℤ) :
    Bit (p.field (.track (.signal b) .main) i t) := by
  rw [field,Aisle.base,p.signal high,Aisle.signalBit,debit]
  by_cases near : -15 ≤ i ∧ i ≤ 33
  · rw [p.stash_empty near]
    unfold lamp Bit
    split_ifs <;> omega
  · have blank : i ≠ -1 ∧ i ≠ 0 ∧ i ≠ 1 := by omega
    simp [lamp,blank.1,blank.2.1,blank.2.2,stash_bit]

theorem challenge_bit (high : 180*beat ≤ target) (b : Bool) (i t : ℤ) :
    Bit (p.field (.track (.challenge b) .main) i t) := by
  rw [field,Aisle.base,p.challenge_ink high,Aisle.checkBit,spill]
  by_cases near : -15 ≤ i ∧ i ≤ 33
  · rw [p.stash_empty near,p.stash_empty near]
    unfold lamp Bit
    split_ifs <;> omega
  · have blank : i ≠ -7 ∧ i ≠ 0 ∧ i ≠ 7 := by omega
    simp [lamp,blank.1,blank.2.1,blank.2.2,p.binary high]

theorem stray_bit (u : Stripe) (d : Drift g target) (loose : d.stray) (i t : ℤ) :
    Bit (p.field (.track u d) i t) := by
  have clear : p.slow (.track u d) i t = 0 := by
    cases d with
    | main | high => contradiction
    | _ => cases u <;> rfl
  have colour : (Aisle.track u d).base i = d.catchBit := by
    cases d with
    | main | high => contradiction
    | _ => cases u <;> rfl
  rw [field,colour,ink,clear,add_zero]
  exact d.caught p u loose i t

/-- Every field of the complete display is a bit, even at columns
outside the test interval and at shifted copies of private fields. -/
theorem legible (high : 180*beat ≤ target) (a : Aisle g target) (i t : ℤ) :
    Bit (p.field a i t) := by
  cases a with
  | button s =>
    rw [field,ink,Grid.splash_button,show p.slow (.button s) i t = 0 from rfl,Aisle.base,add_zero,add_zero]
    exact .inl rfl
  | test f d =>
    rw [field,ink,show p.slow (.test f d) i t = 0 from rfl,Aisle.base,add_zero]
    exact Trial.legible p high f i t d
  | track u d =>
    cases d with
    | main =>
      cases u with
      | signal b => exact p.signal_bit high b i t
      | challenge b => exact p.challenge_bit high b i t
    | high s =>
      cases u with
      | signal b =>
        rw [field,ink,Aisle.base,slow,Grid.high,Grid.deflect_signal,zero_add]
        exact p.chirp_bit s i t
      | challenge b => exact p.streak_bit b s i t
    | _ => exact p.stray_bit u _ (by trivial) i t

theorem compare (high : 180*beat ≤ target) (b : Bool) {i : ℤ} (small : i = 0 ∨ i = 1)
    (t : ℤ) : p.field (.track (.signal b) .main) i t = lamp (b = true) := by
  rw [field,p.signal high,p.stash_empty (by omega)]
  rcases small with rfl | rfl <;> simp [debit,lamp,Aisle.base,Aisle.signalBit]

theorem clear (high : 180*beat ≤ target) (b : Bool) (t : ℤ) :
    p.field (.track (.challenge b) .main) 0 t = lamp (b = true) := by
  have mid : -15 ≤ (0:ℤ) ∧ (0:ℤ) ≤ 33 := by decide
  rw [field,p.challenge_ink high,p.stash_empty mid,p.stash_empty mid]
  simp [Aisle.base,Aisle.checkBit,spill,lamp]

end Plan

end

end Planar.Relay
