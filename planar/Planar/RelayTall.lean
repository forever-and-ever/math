import Planar.RelayWake

/-!
# The seven high markers and the ordinary residues
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

/-- A coefficient of the high train polynomial N. -/
def trainCoeff (i : ℤ) :=
  lamp (i = 1 ∨ i = 3) - lamp (i = -1 ∨ i = 0 ∨ i = 4 ∨ i = 5)

theorem trainCoeff_range (i : ℤ) :
    (trainCoeff i = 1 ∨ trainCoeff i = -1) ∧ -1 ≤ i ∧ i ≤ 5 ∨ trainCoeff i = 0 := by
  rw [trainCoeff,lamp,lamp]
  split_ifs <;> omega

theorem trainCoeff_eq (i : ℤ) :
    trainCoeff i = ((MatrixMortality.HeptagonalRelay.N.map fun e => e.2 * lamp (i = e.1))).sum := by
  simp [trainCoeff,MatrixMortality.HeptagonalRelay.N,lamp]
  split_ifs <;> omega

namespace Plan

variable (p : Plan g target)

/-- At a signal family, the finite difference N acts on the
first member of the train. -/
def chirp (s : Slot g target) (i t : ℤ) :=
  trainCoeff i * lamp (p.Sends s.1.driver (t-Pace.H-i*Pace.J))

/-- Challenge contributions from the straight terms of the
ordinary train before applying the paired cross taps. -/
def streak (s : Slot g target) (i t : ℤ) :=
  p.grid (some s) i t - p.grid (some s) i (t-Pace.H)

theorem chirp_bit (s : Slot g target) (i t : ℤ) :
    Bit (lamp (trainCoeff i = -1) + p.chirp s i t) := by
  rcases trainCoeff_range i with ⟨one,_⟩|zero
  · exact absorb one (lamp.bit _)
  · rw [chirp,zero,zero_mul,add_zero]
    exact lamp.bit _

theorem streak_early (b : Bool) (w : Wire g target) (i t : ℤ) :
    p.grid.splash (.track (.challenge b) (.high (w,false))) i t +
      p.streak (w,false) i t = p.grid (some (w,false)) i t := by
  rw [Grid.high,Grid.deflect_high,Grid.kick,streak]
  simp [mate,grid]

theorem streak_late (b : Bool) (w : Wire g target) (i t : ℤ) :
    p.grid.splash (.track (.challenge b) (.high (w,true))) i t +
      p.streak (w,true) i t = -p.grid (some (w,true)) i (t-Pace.H) := by
  rw [Grid.high,Grid.deflect_high,Grid.kick,streak]
  simp [mate,grid]
  abel

theorem streak_bit (b : Bool) (s : Slot g target) (i t : ℤ) :
    Bit (lamp (s.2 = true) + (p.grid.splash (.track (.challenge b) (.high s)) i t +
      p.streak s i t)) := by
  rcases s with ⟨w,side⟩
  cases side with
  | false =>
    rw [p.streak_early,lamp.dark (by simp),zero_add]
    exact p.switched.bit ..
  | true =>
    rw [p.streak_late,lamp.lit rfl]
    have bit := p.switched.bit (some (w,true)) i (t-Pace.H)
    unfold Bit at bit ⊢
    omega

end Plan

end

end Planar.Relay
