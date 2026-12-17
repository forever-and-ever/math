import Planar.RelayDeflect

/-!
# Where programmable taps may coincide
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

variable {x y : Tap} {z v : Site g target} {s : Slot g target}

theorem direct_main : direct x z = .main ↔ z = some (barrel x) := by
  rw [direct]
  split
  · next h => simp [h]
  · next h => split <;> simp [h,knot]

theorem back_main : back x z ≠ .main := by rw [back]; split <;> simp [knot]

theorem direct_high : direct x z ≠ .high s := by
  rw [direct]
  split
  · simp
  · split <;> simp [knot]

theorem back_high : back x z ≠ .high s := by rw [back]; split <;> simp [knot]

theorem direct_cross {h : v ≠ some s} :
    direct x z = .cross s v h ↔
      (knot x = .cross s v h ∧ z = some (mate (barrel x))) := by
  rw [direct]
  split
  · next e =>
    have ne : z ≠ some (mate (barrel x)) :=
      e.symm ▸ (mt Option.some.inj (mate_ne (barrel x)).symm)
    simp [ne]
  · split
    · next e => simp [e]
    · next ne => simp [ne]

theorem back_cross {h : v ≠ some s} :
    back x z = .cross s v h ↔ (knot x = .cross s v h ∧ z = some (brace x)) := by
  rw [back]
  split
  · next e => simp [e]
  · next ne => simp [ne]

theorem direct_shot {h : v ≠ some (barrel y)} {w : v ≠ some (mate (barrel y))} :
    direct x z = .shot y v h w ↔ x = y ∧ z = v := by
  rw [direct]
  split
  · next e =>
    refine iff_of_false (by simp) ?_
    rintro ⟨rfl,rfl⟩
    exact h e
  · split
    · next e =>
      refine iff_of_false (by simp [knot]) ?_
      rintro ⟨rfl,rfl⟩
      exact w e
    · simp

theorem back_shot {h : v ≠ some (barrel y)} {w : v ≠ some (mate (barrel y))} :
    back x z ≠ .shot y v h w := by rw [back]; split <;> simp [knot]

theorem direct_recoil {h : v ≠ some (brace y)} :
    direct x z ≠ .recoil y v h := by
  rw [direct]
  split
  · simp
  · split <;> simp [knot]

theorem back_recoil {h : v ≠ some (brace y)} :
    back x z = .recoil y v h ↔ x = y ∧ z = v := by
  rw [back]
  split
  · next e =>
    refine iff_of_false (by simp [knot]) ?_
    rintro ⟨rfl,rfl⟩
    exact h e
  · simp

end Jet

end

end Planar.Relay
