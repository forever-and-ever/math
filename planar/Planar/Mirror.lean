import Planar.Channel

/-! # The reflection on a guarded line -/

namespace Planar.Prism.Machine
open Mortality Compiler Tape Sieve
noncomputable section

variable {V : Type} (m : Machine V)

/-- In logical coordinates the denominator changes by this precise amount. -/
def weightAt (x : R) := m.graph.Z^(m.height+1)*x

theorem preserve {b : R} (u : IsUnit b) (a : R) : IsUnit (b-m.weightAt a) :=
  unit_sub u (dvd_mul_of_dvd_left (m.graph.Z_low.trans (dvd_pow_self _ (by omega))) _)

theorem equation (x : R) :
    (m.inverseReflection x-m.graph.gate m.src)*(1+m.shear*(m.graph.gate m.dst-x)) =
      m.graph.Z*(m.graph.gate m.dst-x) := by
  simp only [inverseReflection,add_sub_cancel_left,mul_assoc,restore]

theorem injective : Function.Injective m.inverseReflection := by
  intro x y eq
  let g := m.graph
  have left := m.equation x
  rw [eq] at left
  refine mul_left_cancel₀ g.Z_pos.ne' ?_
  linear_combination (1+m.shear*(m.graph.gate m.dst-y))*left -
    (1+m.shear*(m.graph.gate m.dst-x))*m.equation y

theorem reflected {b : R} (u : IsUnit b) (a : R) :
    m.inverseReflection (m.graph.point m.dst (ratio (-a) (m.preserve u a))) =
      m.graph.point m.src (ratio (m.graph.Z*a) u) := by
  let g := m.graph
  let r := ratio (-a) (m.preserve u a)
  let t := g.gate m.dst-g.point m.dst r
  have eq : t*(b-m.weightAt a)=g.K*a := by
    have h : r*(b-m.weightAt a)= -a := restore _ _
    rw [show t= -(g.K*r) by unfold t; rw [g.frame]; ring]
    rw [neg_mul,mul_assoc,h,mul_neg,neg_neg]
  have div : (1+m.shear*t)*(b-m.weightAt a)=b := by
    rw [add_mul,one_mul,mul_assoc,eq,← mul_assoc,m.weight,weightAt]
    ring
  have prod : ratio t (m.unit t)*b=g.K*a := by
    calc
      _ = ratio t (m.unit t)*((1+m.shear*t)*(b-m.weightAt a)) := congrArg _ div.symm
      _ = _ := by rw [← mul_assoc,restore,eq]
  change g.gate m.src+g.Z*ratio t (m.unit t)=g.point m.src _
  rw [g.frame]
  refine congrArg (g.gate m.src+·) (mul_right_cancel₀ u.ne_zero ?_)
  rw [mul_assoc,prod,mul_assoc,restore]
  ring

end
end Planar.Prism.Machine
