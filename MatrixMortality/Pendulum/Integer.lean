import MatrixMortality.Pendulum.Pair
import MatrixMortality.Echo.Integral
import MatrixMortality.EffectiveMatrix

/-! # Primitive-recursive parameters of the physical pair -/

namespace MatrixMortality.Echo.Beacon

open EffectiveFraction (constQ value_constQ)
open scoped Matrix

variable (p : Beacon)

/-- The length marker and the mark polynomial are already effective in the
three-dimensional column. Recover them before forming the two new weights. -/
theorem costs : ∃ m y : Parameter, ∀ w,
    m.value w=p.capital w ∧ y.value w=p.boost w := by
  obtain ⟨f,eq⟩ := p.effective
  let t := f 2
  let marks := -f 0-constQ (p.readout p.scale 0)-constQ (p.bias p.r)*t
  let x := t^(8*p.period+8)
  let c := (1-t)*constQ (p.mute.readout p.scale 0)+(x-1)*constQ (p.readout p.scale 0)
  let e : Parameter := constQ (p.r^2-1)
  refine ⟨c+3*e+x*(-e+marks)+x^2*c,x^3*constQ (p.r^(3*p.periodSize)),fun w => ?_⟩
  have on : t.value w=p.r^(p.b*w.length) := eq w 2
  have tag : marks.value w=p.marks p.r w := by
    simp [marks,value_constQ,eq,start,on,r]
    ring
  have high : x.value w=p.r^(p.width w) := by
    rw [show x=t^(8*p.period+8) from rfl,EffectiveFraction.value_pow_notation,on,
      ← pow_mul,width,extent,mul_assoc,mul_comm w.length]
  simp only [c,e,EffectiveFraction.value_add_notation,EffectiveFraction.value_sub_notation,
    EffectiveFraction.value_pow_notation,EffectiveFraction.value_mul_notation,
    EffectiveFraction.value_neg_notation,EffectiveFraction.value_one,
    EffectiveFraction.value_ofNatLiteral,value_constQ,on,high,tag,capital,boost,lag]
  constructor
  · ring
  · rw [pow_add,mul_comm 3 (p.width w),pow_mul p.r (p.width w)]

private noncomputable def release (m y : Parameter) : Matrix (Fin 3) (Fin 4) Parameter :=
  !![1,0,0,-1; 0,1,0,1/m; 0,0,1,y/m]

/-- An operation-only representation of both matrices. -/
noncomputable def pairChart (m y : Parameter) : Option Unit → Square (Fin 4) Parameter
  | some _ => fun i j => constQ (p.escapement i j)
  | none => fun i j =>
    constQ (p.load i 0)*release m y 0 j +
    (constQ (p.load i 1)*release m y 1 j + constQ (p.load i 2)*release m y 2 j)

theorem chart_value {m y : Parameter} (v : Seed p)
    (cost : m.value v.bits=v.m) (height : y.value v.bits=v.Y) :
    EffectiveMatrix.value (p.pairChart m y) v.bits=v.pair := by
  have eval (i : Fin 3) (j : Fin 4) :
      (release m y i j).value v.bits=v.unload i j := by
    fin_cases i <;> fin_cases j <;> simp [release,Seed.unload,cost,height]
  funext l i j
  cases l with
  | some a => exact value_constQ _ _
  | none =>
    change (p.pairChart m y none i j).value v.bits=(p.load*v.unload) i j
    simp [pairChart,value_constQ,eval,Matrix.mul_apply,Fin.sum_univ_succ]

end MatrixMortality.Echo.Beacon
