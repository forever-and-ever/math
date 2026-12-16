import MatrixMortality.ReturnPower

/-!
# Exact initial data at the pole

The variable x is 1/(1−w). This trades a potentially large input w for a
bounded coordinate. Index zero of both streams represents wait one. The
fourth and fifth waits are the only later samples needed to control the tail.
-/

namespace MatrixMortality.ReturnHinge.Hinge

open scoped Matrix

variable (p : Hinge)

/-- Offset in the reflection formula. -/
def delta := p.a - 1/p.a

/-- Common factor in the homogeneous frame at wait one. -/
def weight (x : ℚ) := p.a/(p.theta*(1+p.a^2)*x)

/-- The normalized denominator of each image in the return alphabet. -/
def lower (x : ℚ) := stream p.loss p.gain
  (p.theta*(1+p.a^2)*x/p.a) (1+p.a*x) 1

/-- The numerator of the displacement from the pole image. -/
def upper (x : ℚ) := stream p.loss p.gain
  (p.theta*(1+p.a^2)/p.a*((p.theta/p.a-p.a-p.h/p.a)*x-1)/p.h)
  (-(1+p.a*x)/p.a) (p.delta-x)

theorem lower_follows (x : ℚ) : Follows p.loss p.gain (p.lower x) :=
  stream_follows _ _ _ _ _

theorem upper_follows (x : ℚ) : Follows p.loss p.gain (p.upper x) :=
  stream_follows _ _ _ _ _

variable {p} {t d z x : ℚ}

/-- The two distinguished points in affine coordinates on the entrance line. -/
structure Focus (p : Hinge) (t d : ℚ) : Prop where
  /-- The separator kills this point. -/
  kernel : p.k = t+d*(1+p.a)
  /-- The separator writes this point before the diagonal scalings. -/
  image : p.c = t+d*(1-1/p.a)
  /-- The scale is nonzero. -/
  width : d ≠ 0
  /-- Both distinguished points are finite. -/
  finite : p.a ≠ 0
  /-- The trace is nonzero. -/
  trace : p.theta ≠ 0
  /-- The diagonal scaling is invertible. -/
  slope : p.h ≠ 0

namespace Focus

theorem diff (f : p.Focus t d) : p.k ≠ p.c := by
  rw [f.kernel,f.image]
  have gap : p.a^2+1 ≠ 0 := by positivity
  have a := f.finite
  intro eq
  have scaled : d*(p.a^2+1) ≠ 0 := mul_ne_zero f.width gap
  refine scaled ?_
  have line := congrArg (p.a * ·) eq
  field_simp at line
  linear_combination line

theorem trace_eq (f : p.Focus t d) :
    (1-p.h)*t = d*(p.theta/p.a-1-p.a+p.h-p.h/p.a) := by
  have a := f.finite
  have gap := sub_ne_zero.mpr f.diff
  have beta_eq : p.beta*(p.k-p.c) = p.k-p.h*p.c := div_mul_cancel₀ _ gap
  have e := beta_eq
  rw [f.kernel,f.image] at e
  unfold theta
  field_simp
  field_simp at e
  linear_combination -e

theorem weight_ne (f : p.Focus t d) (hx : x ≠ 0) : p.weight x ≠ 0 := by
  exact div_ne_zero f.finite (mul_ne_zero (mul_ne_zero f.trace (by positivity)) hx)

private theorem start (f : p.Focus t d) (hx : x ≠ 0)
    (read : p.v*z-p.b = t+d*(1-1/x)) :
    p.letter 1 *ᵥ ray z =
      p.weight x • frame (p.h^2*(t+d)+p.b) (p.h^2*d) (p.lower x 0) (p.upper x 0) := by
  have a := f.finite
  have h := f.slope
  have ht := f.trace
  have sq : 1+p.a^2 ≠ 0 := by positivity
  have first : p.h*p.v*z+(1-p.h)*p.b = p.h*(t+d*(1-1/x))+p.b := by
    rw [← read]
    ring
  rw [reset]
  ext k
  fin_cases k <;>
    simp [frame,ray,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,lower,upper,stream,weight]
  · rw [first]
    field_simp
    have line := f.trace_eq
    field_simp at line
    linear_combination x*p.h * line
  · field_simp

private theorem second (f : p.Focus t d) (hx : x ≠ 0)
    (read : p.v*z-p.b = t+d*(1-1/x)) :
    p.letter 2 *ᵥ ray z = (p.theta*p.weight x) •
      frame (p.h^2*(t+d)+p.b) (p.h^2*d) (p.lower x 1) (p.upper x 1) := by
  have a := f.finite
  have ht := f.trace
  have sq : 1+p.a^2 ≠ 0 := by positivity
  have gap := sub_ne_zero.mpr f.diff.symm
  have coeff : p.test p.k ⬝ᵥ ray z = p.theta*p.weight x*(1+p.a*x) := by
    have cast : p.test p.k ⬝ᵥ ray z = (p.v*z-p.b-p.k)/(p.c-p.k) := by
      simp [test,ray,dotProduct,Fin.sum_univ_succ]
      ring
    rw [cast,read]
    unfold weight
    field_simp
    rw [f.kernel,f.image]
    field_simp
    ring
  rw [p.separator f.diff,Matrix.vecMulVec_mulVec,coeff]
  ext k
  fin_cases k <;> simp [point,frame,lower,upper,stream,f.image,MulOpposite.smul_eq_mul_unop]
  field_simp
  ring

private theorem third (f : p.Focus t d) (hx : x ≠ 0)
    (read : p.v*z-p.b = t+d*(1-1/x)) :
    p.letter 3 *ᵥ ray z = (p.theta^2*p.weight x) •
      frame (p.h^2*(t+d)+p.b) (p.h^2*d) (p.lower x 2) (p.upper x 2) := by
  have a := f.finite
  have ht := f.trace
  have sq : 1+p.a^2 ≠ 0 := by positivity
  have coeff (u : ℚ) : p.test u ⬝ᵥ ray z = (t+d*(1-1/x)-u)/(p.c-p.k) := by
    rw [← read]
    simp [test,ray,dotProduct,Fin.sum_univ_succ]
    ring
  rw [p.hinge f.diff,Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec,Matrix.vecMulVec_mulVec,coeff,coeff]
  have gap := sub_ne_zero.mpr f.diff.symm
  have wgt : p.theta^2*p.weight x = p.beta*p.a/x := by
    unfold weight
    field_simp
    simp only [theta]
  rw [wgt]
  ext k
  fin_cases k <;>
    simp [point,frame,lower,upper,stream,delta,MulOpposite.smul_eq_mul_unop] <;>
    field_simp <;> rw [f.kernel,f.image] <;> field_simp <;> ring

/-- All returns, starting at wait one. No division by an output coordinate
is needed, even at the separator. -/
theorem action (f : p.Focus t d) (hx : x ≠ 0)
    (read : p.v*z-p.b = t+d*(1-1/x)) (n : ℕ) :
    p.letter (n+1) *ᵥ ray z = (p.theta^n*p.weight x) •
      frame (p.h^2*(t+d)+p.b) (p.h^2*d) (p.lower x n) (p.upper x n) :=
  p.frames f.diff f.trace (p.lower_follows x) (p.upper_follows x)
    (f.start hx read) (f.second hx read) (f.third hx read) n

theorem fourth (f : p.Focus t d) (x : ℚ) :
    p.lower x 3 = 1-(p.a^3*x+p.a^2*(1+p.h)-p.a*p.h*x)/((1+p.a^2)*p.theta) ∧
    p.upper x 3 = p.delta-(p.a^4*x+p.a^3-p.a*p.h+p.h*x)/((1+p.a^2)*p.theta) := by
  have a := f.finite
  have h := f.slope
  have ht := f.trace
  have sq : 1+p.a^2 ≠ 0 := by positivity
  rw [p.lower_follows x 0,p.upper_follows x 0]
  constructor <;> simp [lower,upper,stream,loss,gain,delta] <;> field_simp <;> ring

end Focus
end MatrixMortality.ReturnHinge.Hinge
