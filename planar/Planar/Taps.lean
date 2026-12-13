import Planar.Aperture

/-! # One reflected shear between two states -/

namespace Planar.Prism
open Mortality Compiler Tape Sieve
noncomputable section

/-- One ordinary graph and one additional matrix. The latter consumes
one blank block at src, changes sign and subtracts the shifted signal
from the denominator. -/
structure Machine (V : Type) where
  /-- Finite controller. -/
  graph : Graph V
  /-- Source of the reflection. -/
  src : V
  /-- Return state. -/
  dst : V
  /-- The shear exponent is height + 1. -/
  height : Nat
  high : 0<height

namespace Machine
variable {V : Type} (m : Machine V)

/-- Shear on the raw line. -/
def shear :=
  let g := m.graph
  g.Z^m.height*(grain^(g.size-(g.focus+1))*q^6*
    ratio 1 (g.lens.gain_unit.mul g.unscaled))

theorem weight : m.shear*m.graph.K=m.graph.Z^(m.height+1) := by
  let g := m.graph
  have cut : grain^(g.size-(g.focus+1))*grain^g.focus*(q^6*q^8)=g.Z := by
    rw [← pow_add,← pow_add,show q^(6+8)=grain from rfl,← pow_succ,
      show g.size-(g.focus+1)+g.focus+1=g.size by have := g.bounds; omega]
    rfl
  let u := g.lens.gain_unit.mul g.unscaled
  have inv := restore 1 u
  rw [pow_succ]
  unfold shear Graph.K Graph.gain Lens.scale
  change g.Z^m.height*(_*_*ratio 1 u)*_=_
  rw [mul_assoc]
  refine congrArg (g.Z^m.height * ·) ?_
  rw [← cut]
  linear_combination (grain^(g.size-(g.focus+1))*grain^g.focus*(q^6*q^8))*inv

theorem shear_low : pole ∣ m.shear :=
  dvd_mul_of_dvd_left (m.graph.Z_low.trans (dvd_pow_self _ m.high.ne')) _

theorem shear_small : 4*|m.shear|≤1 := by
  let g := m.graph
  have bound : 1≤g.U := le_add_of_nonneg_right (pow_pos grain_pos _).le
  have ok := abs_le.mp (Lens.left_fits g.lens).real
  norm_num [Shadow.left,grid] at ok
  have low : 1≤2*g.lens.gain := by
    have r := g.lens.ranges
    unfold Lens.gain
    linarith only [ok.2,mul_lt_mul_of_pos_left r.2.2.2 r.1]
  have lo : 1≤2*|g.lens.gain*g.U| := by
    linarith only [low,mul_le_mul_of_nonneg_left bound g.lens.gain_range.1.le,
      le_abs_self (g.lens.gain*g.U)]
  have inv : |ratio 1 (g.lens.gain_unit.mul g.unscaled)|≤2 :=
    cap_ratio cap_one lo (by norm_num)
  have small : |q^6|≤1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr (by constructor <;> linarith only [q_range.1,q_range.2]))
  have mag := cap_mul (cap_mul (cap_pow (g.size-(g.focus+1))) small
    (show (1:R)*1≤1 by norm_num)) inv (show (1:R)*2≤2 by norm_num)
  have tiny := pow_le_of_le_one g.Z_pos.le
    (show g.Z≤1 from pow_le_one₀ grain_pos.le grain_le) m.high.ne'
  change 4*|g.Z^m.height*_|≤1
  rw [abs_mul,abs_of_pos (pow_pos g.Z_pos _)]
  have total := mul_le_mul tiny mag (abs_nonneg _) g.Z_pos.le
  have dark : 1000000000*g.Z≤1 := faint g.size_pos
  linarith only [total,dark]

/-- The inverse denominator is a unit for every local argument. -/
theorem unit (t : R) : IsUnit (1+m.shear*t) :=
  unit_add isUnit_one (dvd_mul_of_dvd_left m.shear_low _)

/-- Inverse on the raw line: recenter, undo the reflected shear, restore a blank block. -/
def inverseReflection (x : R) : R :=
  let t := m.graph.gate m.dst-x
  m.graph.gate m.src+m.graph.Z*ratio t (m.unit t)

end Machine

end
end Planar.Prism
