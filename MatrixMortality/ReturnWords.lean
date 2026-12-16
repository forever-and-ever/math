import MatrixMortality.ReturnExclusions

/-!
# The four exact spelling identities

The last two cumulative counts can carry a bit and a write. Their
decreasing combination is interpreted only at the exceptional gate.
-/

namespace MatrixMortality.ReturnHinge

/-- The word for a plain zero, in reversed cumulative counts. -/
def plainZero : List ℤ := [2,0,0,0,0,0,0]

/-- The word for a plain one. -/
def plainOne : List ℤ := [1,0,0,0,0,0,0]

/-- The word for an activated zero. -/
def writeZero : List ℤ := [2,2,0,0,0,0,0]

/-- Prepend a bit with an optional write to a point in the data chart. -/
def pre {q : ℚ} (g : Dial q) (bit fee z : ℚ) :=
  g.zero+g.step*bit+q^7*(z-g.zero-g.step*fee)

variable {q x y z : ℚ} {s : Place q} {g : Dial q}

namespace Dial.Fit

theorem pulse (f : g.Fit s) : g.u^5*(g.v^2-1) = -q^7*g.step*g.mask := by
  have u := f.product
  have v : 1+g.v=q^8*g.mask := by rw [v]; ring
  rw [Dial.step,show g.v^2-1 = (1+g.v)*(g.v-1) by ring,v]
  linear_combination q^7*g.u^5*(1-g.v)*g.mask*u

theorem plain_zero (f : g.Fit s) (x : ℚ) : spell g plainZero x = pre g 0 0 x := by
  have id := f.block
  simp only [plainZero,pre,mul_zero,add_zero,sub_zero]
  rw [show g.zero+q^7*(x-g.zero) = ReturnHinge.block g+q^7*x by linear_combination id]
  norm_num [spell,ReturnHinge.block,zpow_neg]
  ring

theorem plain_one (f : g.Fit s) (x : ℚ) : spell g plainOne x = pre g 1 0 x := by
  have eq : spell g plainOne x = spell g plainZero x+g.step := by
    have v := f.vneg.ne
    norm_num [spell,plainOne,plainZero,Dial.step,Dial.u,zpow_neg]
    field_simp
    ring
  rw [eq,f.plain_zero,pre,pre]
  ring

theorem write_zero (f : g.Fit s) (x : ℚ) :
    spell g writeZero x = pre g 0 g.mask x := by
  have eq : spell g writeZero x = spell g plainZero x+g.u^5*(g.v^2-1) := by
    have v := f.vneg.ne
    norm_num [spell,writeZero,plainZero,Dial.u,zpow_neg]
    field_simp
    ring
  rw [eq,f.plain_zero,pre,pre,f.pulse]
  ring

theorem point (f : g.Fit s) (x : ℚ) :
    g.t+g.d*x = g.v^6*g.data (g.base-g.gain*x) := by
  rw [t,data,data,Dial.d]
  linear_combination (g.gain*x)*f.scale

theorem activate (f : g.Fit s) (x : ℚ) :
    spell g early (g.v^(-3:ℤ)*g.device.jump (g.t+g.d*x)) =
      pre g 1 g.mask (g.data (g.base-g.gain*x)) := by
  let a := g.data (g.base-g.gain*x)
  have eq : spell g early (g.v^(-3:ℤ)*g.device.jump (g.v^6*a)) =
      spell g plainOne a+g.u^5*(g.v^2-1) := by
    have v := f.vneg.ne
    rw [jump_eq f]
    norm_num [spell,early,plainOne,Dial.u,zpow_neg]
    field_simp
    ring
  rw [f.point,eq,f.plain_one,pre,pre,f.pulse]
  dsimp only [a]
  ring

theorem nonzero (f : g.Fit s) : g.step ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ f.reset.1.ne') f.vneg.ne)
    (sub_ne_zero.mpr (by linarith [f.vneg]))

end Dial.Fit

theorem pre_eq (g : Dial q) (x y b : ℚ) :
    pre g b y (g.data (x+y)) = g.data (b+q^7*x) := by
  rw [pre,Dial.data,Dial.data]
  ring

end MatrixMortality.ReturnHinge
