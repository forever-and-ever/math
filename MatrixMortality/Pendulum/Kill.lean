import MatrixMortality.Pendulum.Shift
import MatrixMortality.Pendulum.Approach

/-!
# Erasing any surviving line

A successful computation kills a line. The available motions first
bring an arbitrary line to the vertical, then aim it into the kernel
of a suitably extended copy of the computation.
-/

open scoped Matrix
namespace MatrixMortality.Echo

theorem Kill.shift {α : Type*} {f : α → Plane} {x y d : ℚ}
    (h : Kill f x (y+d*x)) (shift : Motion f 1 d) : Kill f x y := by
  refine h.through shift ?_
  funext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,add_comm]

namespace Beacon.Seed
variable {p : Beacon} (v : Seed p)

theorem all_of_vertical (vertical : Kill v.moves 0 1) (x y : ℚ) : Kill v.moves x y := by
  by_cases zero : x=0
  · simpa [zero] using vertical.scale y
  obtain ⟨d,nz,group⟩ := v.shifts
  obtain ⟨w,k,e,turn,pole⟩ := v.pole d nz (y/x)
  have moved : Kill v.moves x (y+(d:ℚ)*k*x) := by
    let z := y+(d:ℚ)*k*x
    let b := -p.charge w*x + p.ratio w*(v.m-v.Y*p.toll w)*z
    have target : Kill v.moves 0 b := by simpa using vertical.scale b
    refine target.through (v.play e) ?_
    rw [pass]
    change ![_,b]=_
    have hit : (v.m-p.charge w)*x-p.ratio w*(v.Y*p.toll w)*z=0 := by
      rw [pole,turn]
      unfold z
      field_simp
      ring
    rw [hit]
  exact moved.shift (group k)

namespace Approach
variable {v} {d u : p.coins} (a : v.Approach u d)

theorem steer {x y : ℚ} (line : (a.L:ℚ)*x= -p.r*a.Z*y) : Kill v.moves x (x+y) := by
  let w := a.turn
  refine Kill.through (v.kernel a.cut a.paid (x := (v.m-p.charge w)*x-
    p.ratio w*(v.Y*p.toll w)*(x+y))
    (y := -p.charge w*x+p.ratio w*(v.m-v.Y*p.toll w)*(x+y)) ?_) (v.play a.entry) (v.pass _ _ _)
  have eq : -p.charge w*x+p.ratio w*(v.m-v.Y*p.toll w)*(x+y)=a.slope*
      ((v.m-p.charge w)*x-p.ratio w*(v.Y*p.toll w)*(x+y)) := by
    unfold w
    rw [a.ratio]
    linear_combination -(1+p.r)*line + x*a.left + p.r*(x+y)*a.right
  rw [eq,← mul_assoc,a.kernel,one_mul]

theorem from_spoke (unit : u≠0) (cost : v.m=(((1+p.rate)*u:p.coins):ℚ))
    (nz : d≠0) (group : ∀ i : p.coins, Motion v.moves 1 ((d:ℚ)*i))
    (mark : a.Z≠0) (z : p.coins) : Kill v.moves 1 z := by
  obtain ⟨c,b,hc⟩ := a.solve
  let g := -p.rate*a.Z
  have good : g≠0 := mul_ne_zero (neg_ne_zero.mpr p.rate_unit.ne_zero) mark
  obtain ⟨w,l,entry,turn,silent,price,k,hk⟩ :=
    v.dial cost (d*u*g) (c*g*(z-1)) (mul_ne_zero (mul_ne_zero nz unit) good)
  let i := b*(z-1)+a.L*k
  have target : a.L*l=g*u*(z+d*i-1) := by
    unfold i
    linear_combination a.L*hk+g*(z-1)*hc
  have line : (a.L:ℚ)*l= -p.r*a.Z*((u:ℚ)*(z+(d:ℚ)*i-1)) := by
    simpa [g,mul_assoc] using congrArg p.coins.subtype target
  have step := (a.steer line).scale (1+p.r)
  refine Kill.shift (d := (d:ℚ)*i) ?_ (group i)
  refine step.through (v.play entry) ?_
  rw [pass,turn,silent]
  have val : v.m-p.charge w=(1+p.r)*l := by simpa using price
  have m : v.m=(1+p.r)*u := by simpa using cost
  funext j
  fin_cases j <;> simp
  · exact val
  · linear_combination val + ((z:ℚ)+d*i-1)*m

include a in
theorem vertical (unit : u≠0) (cost : v.m=(((1+p.rate)*u:p.coins):ℚ))
    (nz : d≠0) (group : ∀ i : p.coins, Motion v.moves 1 ((d:ℚ)*i)) :
    Kill v.moves 0 1 := by
  by_cases zero : a.Z=0
  · have line : (a.L:ℚ)*0= -p.r*a.Z*1 := by simp [zero]
    simpa using a.steer line
  obtain ⟨w,e,rate,shift⟩ := v.single
  obtain ⟨k,div⟩ := v.punch_unit.dvd (a := u)
  have right := (a.from_spoke unit cost nz group zero (1-k)).scale (-(v.Y*p.toll w))
  refine right.through (v.play e) ?_
  have m : v.m=v.Y*p.toll w*k := by
    rw [cost,div,shift]
    simp [mul_assoc]
  rw [pass,rate]
  funext j
  fin_cases j <;> simp [m]
  ring

end Approach

theorem complete (run : p.Extinct 0 v.bits) : IsMortal v.moves := by
  obtain ⟨d,nz,group⟩ := v.shifts
  obtain ⟨u,cost⟩ := v.credit
  have unit : u≠0 := by
    intro zero
    exact v.m_ne (by simpa [zero] using cost)
  obtain ⟨a⟩ := v.approach nz cost run
  have erased := a.vertical unit cost nz group
  exact v.mortal a.cut a.paid (v.all_of_vertical erased _ _)

end Beacon.Seed
end MatrixMortality.Echo
