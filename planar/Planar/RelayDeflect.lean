import Planar.RelayLateral

/-!
# Separating cross pulses from programmed output
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

namespace Jet

theorem hook_high {s w : Slot g target} {z : Site g target} :
    hook s z = .high w ↔ s = mate w ∧ z = some s := by
  rw [hook]
  split
  · next h =>
    have eq : mate s = w ↔ s = mate w :=
      ⟨fun e => by rw [← e,mate_involutive],fun e => by rw [e,mate_involutive]⟩
    simp [eq,h]
  · next h => simp [h]

theorem hook_cross {s w : Slot g target} {z v : Site g target} {h : v ≠ some w} :
    hook s z = .cross w v h ↔ s = w ∧ z = v := by
  rw [hook]
  split
  · next eq =>
    exact iff_of_false (by simp) (fun ⟨a,b⟩ => h (b.symm.trans (eq.trans (congrArg some a))))
  · simp

end Jet

namespace Grid

variable (x : Grid g target)

/-- Only the paired challenge taps. -/
def deflect (u : Stripe) (d : Drift g target) (i t : ℤ) :=
  ∑ b, ∑ s, x.dropAt (.inr (.inl (b,s))) (.track u d) i t

/-- All primary and auxiliary taps. -/
def program (u : Stripe) (d : Drift g target) (i t : ℤ) :=
  ∑ v : Tap, ∑ b, x.dropAt (.inr (.inr (.inl (v,b)))) (.track u d) i t

theorem splash_track (u : Stripe) (d : Drift g target) (i t : ℤ) :
    x.splash (.track u d) i t = x.deflect u d i t + x.program u d i t := by
  rw [splash_eq,deflect,program]
  simp [dropAt,Jet.dest]

theorem deflect_signal (b : Bool) (d : Drift g target) (i t : ℤ) :
    x.deflect (.signal b) d i t = 0 := by simp [deflect,dropAt,Jet.dest]

/-- Response of the tap aimed at s, when firing on z. -/
def kick (s : Slot g target) (z : Site g target) (i t : ℤ) :=
  (if s.2 then 1 else -1) * x z i (t-if s.2 then Pace.H else 0)

theorem deflect_challenge (b : Bool) (d : Drift g target) (i t : ℤ) :
    x.deflect (.challenge b) d i t =
      ∑ s, ∑ z, if Jet.hook s z = d then x.kick s z i t else 0 := by
  rw [deflect,Fintype.sum_eq_single b]
  · simp [dropAt,Jet.dest,Jet.sign,Jet.delay,Jet.column,kick]
  · intro k ne
    simp [dropAt,Jet.dest,ne]

theorem deflect_high (b : Bool) (s : Slot g target) (i t : ℤ) :
    x.deflect (.challenge b) (.high s) i t = x.kick (mate s) (some (mate s)) i t := by
  rw [deflect_challenge,Fintype.sum_eq_single (mate s)]
  · simp [Jet.hook_high]
  · intro w ne
    simp [Jet.hook_high,ne]

theorem deflect_cross (b : Bool) (s : Slot g target) (z : Site g target) (h : z ≠ some s)
    (i t : ℤ) : x.deflect (.challenge b) (.cross s z h) i t = x.kick s z i t := by
  rw [deflect_challenge,Fintype.sum_eq_single s]
  · simp [Jet.hook_cross]
  · intro w ne
    simp [Jet.hook_cross,ne]

theorem deflect_clear (u : Stripe) {d : Drift g target} (avoid : ∀ s z, Jet.hook s z ≠ d)
    (i t : ℤ) : x.deflect u d i t = 0 := by
  cases u with
  | signal b => exact x.deflect_signal b d i t
  | challenge b => simp [deflect_challenge,avoid]

theorem deflect_main (u : Stripe) (i t : ℤ) : x.deflect u .main i t = 0 := by
  refine x.deflect_clear u ?_ i t
  intro s z
  rw [Jet.hook]; split <;> simp

end Grid

end

end Planar.Relay
