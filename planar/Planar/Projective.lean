import Planar.Prism

/-! # Rational inverse branches as integer matrices -/

namespace Planar.Sieve
open Mortality Compiler Tape
noncomputable section

/-- The affine chart of the physical projective line. -/
def ray (x : R) : Vec2 := ⟨x,1⟩

theorem same_ray {x y : R} (h : SameLine (ray x) (ray y)) : x=y := by
  obtain ⟨s,_,eq⟩ := h
  simp only [ray,Vec2.scale,Vec2.mk.injEq,mul_one] at eq
  exact Subtype.ext (by rw [eq.1,← eq.2,one_mul])

private theorem cancel_line {m : Matrix2} (nz : m.Nonsingular) {v w : Vec2}
    (h : SameLine (m.apply v) (m.apply w)) : SameLine v w := by
  cases v
  obtain ⟨s,u,eq⟩ := h
  simp only [Matrix2.apply,Vec2.scale,Vec2.mk.injEq] at eq
  refine ⟨s,u,?_⟩
  simp only [Vec2.scale,Vec2.mk.injEq]
  unfold Matrix2.Nonsingular Matrix2.det at nz
  exact ⟨mul_left_cancel₀ nz (by linear_combination m.d*eq.1-m.b*eq.2),
    mul_left_cancel₀ nz (by linear_combination m.a*eq.2-m.c*eq.1)⟩

/-- The matrix acts in the direction opposite to the map on the interval. -/
structure Realizes (f : R → R) (m : IntMatrix2) : Prop where
  nonsingular : m.Nonsingular
  forward : ∀ x, SameLine (m.cast.apply (ray (f x))) (ray x)

theorem Realizes.back {f : R → R} {m : IntMatrix2} (h : Realizes f m)
    {x : R} {v : Vec2} (line : SameLine (m.cast.apply v) (ray x)) :
    SameLine v (ray (f x)) :=
  cancel_line (IntMatrix2.cast_nonsingular h.nonsingular) (line.trans (h.forward _).symm)

/-- One multiplier clears four rational coefficients. -/
theorem common (a b c d : R) :
    ∃ s : R, ∃ i j k l : Int, s≠0 ∧ s*a=i ∧ s*b=j ∧ s*c=k ∧ s*d=l := by
  obtain ⟨i,p,x,hp⟩ := a.property
  obtain ⟨j,q,y,hq⟩ := b.property
  obtain ⟨k,r,z,hr⟩ := c.property
  obtain ⟨l,t,u,ht⟩ := d.property
  refine ⟨(p:R)*q*r*t,i*q*r*t,p*j*r*t,p*q*k*t,p*q*r*l,
    ((((int_unit x).mul (int_unit y)).mul (int_unit z)).mul (int_unit u)).ne_zero,
    Subtype.ext ?_,Subtype.ext ?_,Subtype.ext ?_,Subtype.ext ?_⟩
  · push_cast; linear_combination (q*r*t)*hp
  · push_cast; linear_combination (p*r*t)*hq
  · push_cast; linear_combination (p*q*t)*hr
  · push_cast; linear_combination (p*q*r)*ht

theorem represent (f : R → R) (a b c d : R) (det : a*d-b*c≠0)
    (eq : ∀ x, f x*(c*x+d)=a*x+b) :
    ∃ m : IntMatrix2, Realizes f m := by
  obtain ⟨s,i,j,k,l,nz,hi,hj,hk,hl⟩ := common a b c d
  have h : (i:R)*l-j*k=s^2*(a*d-b*c) := by rw [← hi,← hj,← hk,← hl]; ring
  have good : (i:R)*l-j*k≠0 := h.symm ▸ mul_ne_zero (pow_ne_zero _ nz) det
  refine ⟨⟨l,-j,-k,i⟩,?_,fun x => ?_⟩
  · simp only [IntMatrix2.Nonsingular,IntMatrix2.det,neg_mul_neg,mul_comm l]
    exact_mod_cast good
  · have id : f x*(k*x+l:R)=i*x+j := by
      rw [← hi,← hj,← hk,← hl]
      linear_combination s*eq x
    have cross : (l:R)*f x-j= (i-k*f x)*x := by linear_combination id
    have ne : (i:R)-k*f x≠0 := by
      intro e
      exact good (by linear_combination l*e+k*cross+k*x*e)
    refine ⟨((i:R)-k*f x:R),by exact_mod_cast ne,?_⟩
    simp only [ray,IntMatrix2.cast,Vec2.scale,Matrix2.apply,Vec2.mk.injEq]
    push_cast
    have line := congrArg (fun v : R => (v:Rat)) cross
    push_cast at line
    exact ⟨by linear_combination line,by ring⟩

end
end Planar.Sieve
