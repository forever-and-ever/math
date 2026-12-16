import MatrixMortality.ReturnProgram
import MatrixMortality.HeptagonalRelay

/-!
# The seven-phase response

Writing x for the delayed unit, multiply the Laurent numerator N by
x before estimating it. No bound on an inverse power of the radix is
needed. The denominator and both factors of the gain are local units.
-/

namespace MatrixMortality.HeptagonalRelay
open ReturnHinge

/-- The first factor of the signal numerator. -/
def tooth (x : ℚ) := 1+x+x^2

/-- The second factor. -/
def hub (x : ℚ) := 1+x^2

/-- The train polynomial. -/
def wheel (x : ℚ) := 1+x+x^2+x^3+x^4+x^5+x^6

/-- Remove the pole of N by shifting it one column. -/
def blade (x : ℚ) := -1-x+x^2+x^4-x^5-x^6

/-- Gain before duplicating the signal. -/
def gear (x : ℚ) := tooth x*hub x/wheel x

/-- Pole parameter. -/
def rim (x : ℚ) := -tooth x/hub x

variable {q x : ℚ} {s : Place q} {T n : ℕ}

theorem train (x : ℚ) : value x D = wheel x := by
  norm_num [value,ones,D,wheel,zpow_ofNat]
  ring

theorem numerator (x : ℚ) : value x U = tooth x*hub x := by
  norm_num [value,U,tooth,hub,zpow_ofNat]
  ring

theorem impulse (hx : x ≠ 0) : x*value x N = blade x := by
  norm_num [value,N,blade,zpow_ofNat]
  field_simp
  ring

theorem blade_eq (x : ℚ) : blade x = x*(tooth x^2-hub x^2)-wheel x := by
  rw [blade,wheel,tooth,hub]
  ring

/-- One copy of the signal, with its leading x removed at the launch. -/
theorem launch (h : hub x ≠ 0) : gear x*(1+rim x) = -x*tooth x/wheel x := by
  have line : 1+rim x = -x/hub x := by
    rw [rim]
    field_simp
    rw [hub,tooth]
    ring
  rw [line,gear]
  field_simp

/-- Eliminate a wheel by a complete set of seven firings. -/
theorem discharge (h : wheel x ≠ 0) :
    blade x/wheel x * value x D = blade x := by rw [train,div_mul_cancel₀ _ h]

/-- Bounds on the three denominators and the one-pole numerator. -/
structure Mesh {q : ℚ} (s : Place q) (x : ℚ) : Prop where
  /-- Small delayed unit. -/
  base : Meter s 1 x
  /-- Nonzero first factor. -/
  tooth_ne : tooth x ≠ 0
  /-- Nonzero second factor. -/
  hub_ne : hub x ≠ 0
  /-- Nonzero wheel. -/
  wheel_ne : wheel x ≠ 0
  /-- Reciprocal second factor. -/
  inner : Meter s 2 (hub x)⁻¹
  /-- Reciprocal wheel. -/
  outer : Meter s 2 (wheel x)⁻¹

namespace Mesh

theorem build (d : Deferred s 1 n x) (late : 1 ≤ n) (h : Quiet q T) : Mesh s x := by
  have v := d.total h.small
  have shift := d.lower h.small late
  have hd : Deferred s 1 1 (hub x-1) := by
    rw [hub,add_sub_cancel_left,sq]
    exact (shift.mul v).relax (by norm_num)
  have td : Deferred s 2 1 (tooth x-1) := by
    rw [tooth,show 1+x+x^2-1=x+x*x by ring]
    exact (shift.add (shift.mul v)).relax (by norm_num)
  have wd : Deferred s 6 1 (wheel x-1) := by
    have co := ((((Meter.one.add v).add (v.power 2)).add (v.power 3)).add (v.power 4)).add
      (v.power 5)
    rw [wheel,show 1+x+x^2+x^3+x^4+x^5+x^6-1=x*(1+x+x^2+x^3+x^4+x^5) by ring]
    exact (shift.mul co).relax (by norm_num)
  obtain ⟨u,i⟩ := hd.inverse h.small (by linarith [h.size])
  obtain ⟨w,j⟩ := wd.inverse h.small (by linarith [h.size])
  exact ⟨v,(td.inverse h.small (by linarith [h.size])).1,u,w,i,j⟩

theorem blade_bound (m : Mesh s x) : Meter s 6 (blade x) :=
  let v := m.base
  (((((Meter.one.neg.sub v).add (v.power 2)).add (v.power 4)).sub (v.power 5)).sub
    (v.power 6)).relax (by norm_num)

theorem gear_bound (m : Mesh s x) : Meter s 12 (gear x) := by
  have v := m.base
  rw [gear,div_eq_mul_inv]
  exact ((((Meter.one.add v).add (v.power 2)).mul (Meter.one.add (v.power 2))).mul
    m.outer).relax (by norm_num)

theorem offset (m : Mesh s x) (d : Deferred s 1 n x) : Deferred s 2 n (rim x-(-1)) := by
  have line : rim x-(-1) = -(x*(hub x)⁻¹) := by
    have nz := m.hub_ne
    rw [rim]
    field_simp
    rw [tooth,hub]
    ring
  rw [line]
  exact (d.mul m.inner).neg.relax (by norm_num)

theorem gain (m : Mesh s x) (d : Deferred s 1 n x) :
    Deferred s 6 n (gear x-1) := by
  have line : gear x-1 = x*(x-x^4-x^5)*(wheel x)⁻¹ := by
    have nz := m.wheel_ne
    rw [gear]
    field_simp
    rw [tooth,hub,wheel]
    ring
  have v := m.base
  rw [line]
  exact ((d.mul ((v.sub (v.power 4)).sub (v.power 5))).mul m.outer).relax (by norm_num)

theorem restore (m : Mesh s x) (hx : x ≠ 0) :
    value x N / wheel x =
      -gear x*(rim x-1/rim x)-x⁻¹ := by
  have id := (impulse hx).trans (blade_eq x)
  have eq : value x N = (x*(tooth x^2-hub x^2)-
      wheel x)/x := by rw [← id,mul_div_cancel_left₀ _ hx]
  have u := m.tooth_ne
  have v := m.hub_ne
  have w := m.wheel_ne
  rw [eq,rim,gear]
  field_simp
  ring

end Mesh
end MatrixMortality.HeptagonalRelay
