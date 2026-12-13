import Planar.Radix

/-! # The two inverse affine letters -/

namespace Planar.Sieve
open Mortality Tape
noncomputable section

/-- The adjustable part of the translation is invisible in the first
two physical digits. -/
structure Lens where
  /-- Tail printed by the third spelling of a digit. -/
  tint : R
  small : |tint|≤3

namespace Lens
variable (l : Lens)

private theorem den : IsUnit (1+q^2) :=
  unit_add isUnit_one (q_pole.trans (dvd_pow_self _ (by decide)))

/-- Magnitude of the right slope. -/
def B := ratio (1+q+grain+grain^2*l.tint) den

theorem B_eq : l.B*(1+q^2)=1+q+grain+grain^2*l.tint :=
  restore _ den

theorem B_low : pole ∣ 1-l.B := by
  rw [show 1-l.B=l.B*q^2-q-grain-grain^2*l.tint by linear_combination -l.B_eq]
  have h : pole ∣ grain^2 := grain_dvd.trans (dvd_pow_self _ (by decide))
  exact dvd_sub (dvd_sub (dvd_sub (dvd_mul_of_dvd_right
    (q_pole.trans (dvd_pow_self _ (by decide))) _) q_pole) grain_dvd) (dvd_mul_of_dvd_left h _)

theorem B_unit : IsUnit l.B := unit_of fun hit => pole_one ((dvd_sub_left hit).mp l.B_low)

/-- Magnitude of the left slope. -/
def A := ratio (-q) (l.B_unit.pow 2)

theorem A_eq : l.A*l.B^2= -q := restore _ _

theorem A_low : pole ∣ l.A := ratio_dvd _ (dvd_neg.mpr q_pole)

/-- Translation gained by interchanging two unlike letters. -/
def gain := 1-l.A*l.B

theorem gain_unit : IsUnit l.gain := unit_sub isUnit_one (dvd_mul_of_dvd_left l.A_low _)

/-- Magnitude of the common prefix. -/
def scale := q^8*l.gain

theorem scale_low : pole^8 ∣ l.scale := dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd q_pole _) _

/-- On clearing the fixed denominator, the entire uncertainty is a
multiple of the 28th power of the coding prime. -/
theorem B_exact :
    l.B*((259294^2+51859^2)*259294^26) =
      207435*259294^27+51859^14*259294^14+51859^28*l.tint := by
  have square : q^2*259294^2=(51859:R)^2 := by rw [← mul_pow,q_eq,neg_sq]
  have high : grain^2*259294^28=(51859:R)^28 := by
    rw [show 28=14*2 from rfl,pow_mul,pow_mul,← mul_pow,grain_eq]
  linear_combination (259294^28)*l.B_eq
    - (l.B*259294^26)*square + (259294^27)*q_eq + (259294^14)*grain_eq + l.tint*high

theorem A_exact : l.A*l.B^2*259294 = 51859 := by rw [l.A_eq,neg_mul,q_eq,neg_neg]

/-- Inverse letters: zero means left, one means right. -/
def letter (bit : Bool) (x : R) : R :=
  if bit then 1-l.B*x else l.A*(1-x)

end Lens

end
end Planar.Sieve
