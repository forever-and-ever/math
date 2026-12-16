import Planar.RelayCurtain

/-!
# Prefix denominators at every exit of a panel

Ordinary digits introduce only powers of the radix numerator. An
authorized activation costs the same fixed rational at every socket.
-/

namespace Planar.Relay
open MatrixMortality ReturnHinge Beam

namespace Vacuum

variable {m : Rig} {v : Vacuum m} {x y : ℚ} {h : ℤ} {d : ℤ}

theorem Credit.peel (p : v.Credit (d+m.r*x) h) : v.Credit x h := by
  obtain ⟨n,t,eq⟩ := p
  refine ⟨n+1,(t-h*v.num^n*d)*v.den,?_⟩
  push_cast at eq ⊢
  rw [pow_succ,← eq]
  linear_combination -(h*v.num^n*x)*v.line

theorem Credit.window (ds : List ℤ) (p : v.Credit (pack m.q ds x) h) : v.Credit x h := by
  induction ds with
  | nil => exact p
  | cons _ _ ih => exact ih (Credit.peel p)

theorem Credit.add (p : v.Credit x h) (c : Lattice.Clears h y) : v.Credit (x+y) h := by
  obtain ⟨n,t,eq⟩ := p
  obtain ⟨s,line⟩ := c.scale (v.num^n)
  exact ⟨n,t+s,by rw [mul_add,eq,line,Int.cast_add]⟩

end Vacuum

variable {m : Rig} {v : Vacuum m} {x : Beam} {h : ℤ} {leave gate : Beam → Prop}
  {strict : Bool}

theorem Panel.debit (p : Panel m leave gate strict x)
    (ink : Lattice.Clears h m.ink) (cost : v.Credit x.bias h) :
    Panel m (fun y => leave y ∧ v.Credit y.bias h) gate strict x := by
  induction p with
  | stop here => exact .stop ⟨here,cost⟩
  | ones back _ ih => exact .ones back (ih (Vacuum.Credit.window _ cost))
  | field cap back _ ih =>
    exact .field cap back fun ok => ih ok (Vacuum.Credit.window _ cost)
  | pair bits back _ ih => exact .pair bits back (ih (Vacuum.Credit.window _ cost))
  | choose back _ _ dark fire =>
    have pay := Vacuum.Credit.window socket cost
    exact .choose back (dark pay) (fire (pay.add ink))
  | start cap back _ ih =>
    exact .start cap back fun ok => ih ok (Vacuum.Credit.window _ cost)
  | frame cap back _ ih =>
    exact .frame cap back fun ok => ih ok ((Vacuum.Credit.window _ cost).add ink)
  | endAt cap back balance here => exact .endAt cap back balance here

end Planar.Relay
