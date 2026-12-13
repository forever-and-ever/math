import Planar.Lift

/-! # Clearing the rational coordinates uniformly -/

namespace Planar.Shuttle
open Mortality Compiler Tape OneCounter Prism Sieve
noncomputable section

private theorem ray_line {i j : Int} {x : R} (nz : (j:R)≠0) (eq : (j:R)*x=i) :
    (IntVec2.mk i j).Nonzero ∧ SameLine (IntVec2.mk i j).cast (ray x) := by
  have zero : j≠0 := fun h => nz (by rw [h,Int.cast_zero])
  refine ⟨.inr zero,j,Int.cast_ne_zero.mpr zero,?_⟩
  simp only [ray,Vec2.scale,IntVec2.cast,mul_one,Vec2.mk.injEq,and_true]
  exact (show (j:Rat)*x=i by simpa using congrArg (fun t : R => (t:Rat)) eq).symm

namespace Scale
variable (g : Scale)

theorem start_line : ∃ v : IntVec2, v.Nonzero ∧ SameLine v.cast g.source := by
  let y := g.engine.point g.startAt (ratio (g.radix^(g.addr stepSize-1)*(-1))
    (echo_low (g := g) (g.addr_pos stepSize)).one)
  obtain ⟨a,b,u,hit⟩ := y.property
  exact ⟨⟨a,b⟩,ray_line (x := y) (int_unit u).ne_zero (Subtype.ext (by simpa using hit))⟩

/-- Numerator of the register base before cancellation. -/
def num : Nat := (51859^14)^g.engine.size

/-- Matching denominator of the register base. -/
def den : Nat := (259294^14)^g.engine.size

theorem fraction : g.radix*g.den=g.num := by
  unfold radix Graph.Z num den
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  rw [← mul_pow,grain_eq]

/-- A fixed integer linear combination of two powers. -/
def aim (m : IntMatrix2) (k : Nat) : IntVec2 :=
  ⟨m.a*(g.num^k:Nat)+m.b*(g.den^k:Nat),m.c*(g.num^k:Nat)+m.d*(g.den^k:Nat)⟩

/-- Only one exponent depends on the query. -/
def ends (m : IntMatrix2) (z : Nat) := g.aim m (g.addr z-1)

theorem end_line : ∃ m : IntMatrix2, ∀ z, (g.ends m z).Nonzero ∧
    SameLine (g.ends m z).cast (g.destination z) := by
  let t := g.engine.gate (.inl .stop)
  let f := g.engine.K
  obtain ⟨s,a,b,c,d,nz,ha,hb,hc,hd⟩ := common (t*g.radix+f) t g.radix 1
  refine ⟨⟨a,b,c,d⟩,fun z => ?_⟩
  let k := g.addr z-1
  let e := (g.den:R)^k
  have positive : 0<g.den := pow_pos (by norm_num : (0:Nat)<259294^14) _
  have safe : e≠0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr positive.ne')
  have high : (g.num:R)^k=g.radix^k*e := by rw [← g.fraction,mul_pow]
  have top : ((a*(g.num^k:Nat)+b*(g.den^k:Nat):Int):R) =
      s*e*(t*g.echo (g.addr z)+f*g.radix^k) := by
    push_cast
    rw [high,← ha,← hb,echo,← g.restored (g.addr_pos z)]
    unfold k e
    ring
  have bot : ((c*(g.num^k:Nat)+d*(g.den^k:Nat):Int):R) =
      s*e*g.echo (g.addr z) := by
    push_cast
    rw [high,← hc,← hd,echo,← g.restored (g.addr_pos z)]
    unfold k e
    ring
  have hit : (g.target z).x*g.echo (g.addr z)=g.radix^k := restore _ (echo_low (g := g) (g.addr_pos z)).one
  refine ray_line (j := c*(g.num^k:Nat)+d*(g.den^k:Nat)) (i := a*(g.num^k:Nat)+b*(g.den^k:Nat))
    (x := g.engine.point (.inl .stop) (g.target z).x) ?_ ?_
  · rw [bot]
    exact mul_ne_zero (mul_ne_zero nz safe) (echo_low (g := g) (g.addr_pos z)).one.ne_zero
  · rw [bot,top,Graph.frame]
    linear_combination s*e*f*hit

end Scale

end
end Planar.Shuttle
