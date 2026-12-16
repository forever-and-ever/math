import MatrixMortality.ReturnOrbit

/-!
# Physical parameters of the seven-place device

The two scales are q at a reset and q⁷ at a digit. The construction
only uses rational operations on the four data supplied by the write
circuit. The smallness requirements do not depend on any word length.
-/

namespace MatrixMortality.ReturnHinge

/-- Values supplied by the circuit, at the digit scale. -/
structure Dial (q : ℚ) where
  /-- One write. -/
  mask : ℚ
  /-- Baseline of a segment. -/
  base : ℚ
  /-- Gain of its input signal. -/
  gain : ℚ
  /-- Offset of the two separator points. -/
  edge : ℚ

variable {q : ℚ} {s : Place q}

namespace Dial

variable (g : Dial q)

/-- Toggle slope. -/
def v := -1+q^8*g.mask

/-- Reset slope. -/
def u := q/g.v

/-- Offset for one bit at the last reset. -/
def step := g.u^6*g.v*(1-g.v)

/-- Periodic repetition of the zero word. -/
def zero := (1+g.u+g.u^2+g.u^3+g.u^4+g.u^5+g.u^6*g.v^2)/(1-q^7)

/-- Point carrying the digit stream x. -/
def data (x : ℚ) := g.zero+g.step*x

/-- Physical center. -/
def t := g.v^6*g.data g.base

/-- Physical signal unit. -/
def d := q^6*(g.v^2-g.v)*g.gain

/-- The small diagonal entry of the clock. -/
def h := g.u/g.v

/-- Change of origin at the two-dimensional cut. -/
def b := 1/(1-g.h)

/-- Expression in the entrance chart. -/
def mark (y : ℚ) := g.v*g.t-g.b+g.v*g.d*y

/-- The rank-three letter and the two maps factoring the cut. -/
def device : Hinge where
  v := g.v
  h := g.h
  b := g.b
  k := g.mark (1+g.edge)
  c := g.mark (1-1/g.edge)
  a := g.edge

/-- Tests needed before parsing a return word. -/
structure Fit (s : Place q) : Prop where
  /-- Negative physical base. -/
  sign : q < 0
  /-- Physical smallness. -/
  size : |q| ≤ 1/1000
  /-- Positive perturbation of the toggle. -/
  mask : 0 < g.mask ∧ g.mask ≤ 2
  /-- Segment baseline bound. -/
  base : |g.base| ≤ 1/100
  /-- Signal gain bound. -/
  gain : 1/2 ≤ g.gain ∧ g.gain ≤ 2
  /-- The real pole is outside the interval. -/
  edge : |g.edge+1| ≤ 1/1000
  /-- Locality of the mask. -/
  maskAt : g.mask ∈ s.ring
  /-- Locality of the baseline. -/
  baseAt : Reads s 2 g.base 0
  /-- Leading value of the gain. -/
  gainAt : Reads s 2 g.gain 1
  /-- Leading value of the pole parameter. -/
  edgeAt : Reads s 8 g.edge (-1)

variable {g}

namespace Fit

theorem perturb (f : g.Fit s) : 0 < g.v+1 ∧ g.v+1 ≤ q^8*2 := by
  rw [v,add_right_comm,neg_add_cancel,zero_add]
  exact ⟨mul_pos (lt_of_le_of_ne (by positivity) (pow_ne_zero 8 f.sign.ne).symm) f.mask.1,
    mul_le_mul_of_nonneg_left f.mask.2 (by positivity)⟩

theorem negative (f : g.Fit s) : -1 < g.v ∧ g.v ≤ -(99/100) := by
  have small := Cap.pow (show Cap q (1/1000) from f.size) 8
  have upper : q^8 ≤ 1/1000 := (abs_le.mp (small.relax (by norm_num))).2
  constructor <;> linarith [f.perturb]

theorem vneg (f : g.Fit s) : g.v < 0 := by linarith [f.negative.2]

theorem cap (f : g.Fit s) : Cap g.v 1 :=
  abs_le.mpr ⟨f.negative.1.le,by linarith [f.vneg]⟩

theorem inverse (f : g.Fit s) : Cap g.v⁻¹ 2 := by
  unfold Cap
  rw [abs_inv,abs_of_neg f.vneg,inv_le_comm₀ (by linarith [f.vneg]) (by norm_num)]
  linarith [f.negative.2]

theorem reset (f : g.Fit s) : 0 < g.u ∧ g.u ≤ 1/500 := by
  have lim := Cap.div (show Cap q (1/1000) from f.size) f.inverse
  exact ⟨div_pos_of_neg_of_neg f.sign f.vneg,(abs_le.mp (lim.relax (by norm_num))).2⟩

theorem diagonal (f : g.Fit s) : -(1/8) ≤ g.h ∧ g.h < 0 := by
  have bound : Cap g.u (1/500) := (abs_of_pos f.reset.1).le.trans f.reset.2
  exact ⟨(abs_le.mp ((bound.div f.inverse).relax (by norm_num))).1,
    div_neg_of_pos_of_neg f.reset.1 f.vneg⟩

theorem intercept (f : g.Fit s) : (1-g.h)*g.b=1 := by
  have h : 0 < 1-g.h := by linarith [f.diagonal.2]
  unfold b
  field_simp

theorem product (f : g.Fit s) : g.u*g.v=q := div_mul_cancel₀ q f.vneg.ne

theorem slope (f : g.Fit s) : g.device.u=g.u := div_mul_cancel₀ g.u f.vneg.ne

theorem scale (f : g.Fit s) : g.v^6*g.step = -(q^6*(g.v^2-g.v)) := by
  rw [step,← show (g.u*g.v)^6=q^6 by rw [f.product]]
  ring

theorem center_formula (f : g.Fit s) :
    g.t = g.v^6*g.zero-q^6*(g.v^2-g.v)*g.base := by
  rw [t,data,mul_add,← mul_assoc,f.scale,neg_mul]
  ring

theorem baseline (f : g.Fit s) :
    (1-q^7)*(g.v^6*g.zero) = g.v^6+q*g.v^5+q^2*g.v^4+q^3*g.v^3+
      q^4*g.v^2+q^5*g.v+q^6*g.v^2 := by
  have den : 1-q^7 ≠ 0 := by
    have e : q^7 < 0 := Odd.pow_neg (by decide : Odd 7) f.sign
    linarith
  rw [mul_left_comm,zero,mul_div_cancel₀ _ den]
  conv_rhs => simp only [← f.product]
  ring

end Fit
end Dial
end MatrixMortality.ReturnHinge
