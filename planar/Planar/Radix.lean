import Planar.LocalRing

/-! # One base, small in two places -/

namespace Planar.Sieve
open Mortality Tape
noncomputable section

/-- Divide by a unit, staying in the coefficient ring. -/
def ratio (x : R) {y : R} (u : IsUnit y) : R := x*↑u.unit⁻¹

theorem restore (x : R) {y : R} (u : IsUnit y) : ratio x u*y=x := by
  rw [ratio,mul_assoc,show (↑u.unit⁻¹:R)*y=1 from u.unit.inv_val,mul_one]

theorem ratio_unique {x y t : R} (u : IsUnit y) (eq : t*y=x) : ratio x u=t :=
  mul_right_cancel₀ u.ne_zero ((restore x u).trans eq.symm)

theorem ratio_dvd {x y t : R} (u : IsUnit y) (h : t ∣ x) : t ∣ ratio x u :=
  dvd_mul_of_dvd_left h _

/-- One left and two right letters have joint slope q, small at both places. -/
def q : R := ratio (-pole) (int_unit (d := 259294) (by decide))

theorem q_eq : q*259294= -51859 := by
  have h := restore (-pole) (int_unit (d := 259294) (by decide))
  change ratio _ _ * _ = -pole
  norm_num at h ⊢
  exact h

theorem q_pole : pole ∣ q := ratio_dvd _ (dvd_neg.mpr (dvd_refl _))

theorem q_range : -21 < 100*q ∧ 100*q < -20 := by
  constructor <;> linarith only [q_eq]

/-- Base of a physical digit, not the base of the arithmetic register. -/
def grain : R := q^14

theorem grain_dvd : pole ∣ grain := q_pole.trans (dvd_pow_self _ (by decide : (14:Nat)≠0))

theorem grain_pos : 0 < grain := by
  have h : 0 < -q := by linarith only [q_range.2]
  simpa only [grain,Even.neg_pow (show Even 14 from ⟨7,rfl⟩)] using pow_pos h 14

theorem grain_ne : grain ≠ 0 := grain_pos.ne'

theorem grain_eq : grain*259294^14=51859^14 := by
  rw [grain,← mul_pow,q_eq,Even.neg_pow (show Even 14 from ⟨7,rfl⟩)]

theorem grain_tiny : 5000000000*grain < 1 := by
  refine lt_of_mul_lt_mul_right ?_ (show (0:R) ≤ 259294^14 by norm_num)
  rw [mul_assoc,grain_eq]
  norm_num

theorem grain_le : grain ≤ 1 := by linarith only [grain_tiny]

theorem short_power {n : Nat} (h : 0<n) : grain^n ≤ grain :=
  pow_le_of_le_one grain_pos.le grain_le h.ne'

theorem cancel_unit {x y : R} (u : IsUnit x) {t : R} (h : t ∣ x*y) : t ∣ y :=
  u.dvd_mul_left.mp h

theorem grain_unit {x : R} (h : grain ∣ x) : IsUnit (1-x) :=
  unit_sub isUnit_one (grain_dvd.trans h)

end
end Planar.Sieve
