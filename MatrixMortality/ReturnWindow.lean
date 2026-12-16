import MatrixMortality.ReturnTail
import MatrixMortality.ReturnPole

/-!
# The invariant window of the seven-place reader

The tests on a clock are independent of word length. Every ordinary
return will preserve the same real interval and the same eight-sign
condition. The center and width here are in the original affine chart.
-/

namespace MatrixMortality.ReturnHinge

variable {q t d z : ℚ} {s : Place q} {p : Hinge}

namespace Hinge

/-- Slope at wait one. -/
def u (p : Hinge) := p.h*p.v

/-- Upper edge of the real interval. -/
def top (p : Hinge) := 1/(1-p.u)

/-- A suffix in the two simultaneous tests. -/
def Inside (p : Hinge) (s : Place q) (z : ℚ) := |z| ≤ p.top ∧ Signs s 8 z

/-- The virtual word G F⁻¹ G. It need not be a physical return. -/
def jump (p : Hinge) (z : ℚ) := 1+p.h+p.h^2*p.v*z

end Hinge

/-- Finite conditions on the physical parameters for an unrestricted return word. -/
structure Window (p : Hinge) (s : Place q) (t d : ℚ) : Prop where
  /-- Alignment of the kernel and image of the cut. -/
  focus : p.Focus (p.v*t-p.b) (p.v*d)
  /-- Real bounds for the recurrence. -/
  narrow : p.Narrow
  /-- Leading coefficients for the recurrence. -/
  tuned : p.Tuned s
  /-- Leading coefficients at the reflection. -/
  mouth : Mouth s t d
  /-- The reset has constant one. -/
  intercept : (1-p.h)*p.b = 1
  /-- A pair of ordinary letters scales by q. -/
  radix : p.u*p.v = q
  /-- The toggle is close to minus one. -/
  toggle : Reads s 8 p.v (-1)
  /-- The toggle is a strict contraction. -/
  negative : -1 < p.v ∧ p.v < 0
  /-- The small diagonal term has negative sign. -/
  tiny : -(1/8) ≤ p.h ∧ p.h < 0
  /-- Center and width have bounded magnitude. -/
  center : |t| ≤ 2
  /-- The pole points out of the real interval. -/
  width : 0 < d ∧ d ≤ 1/16
  /-- Distance from the window to the pole. -/
  gap : p.top ≤ t+d/2

namespace Window

theorem toggle_bound (w : Window p s t d) : |p.v| ≤ 1 := by
  rw [abs_of_neg w.negative.2]
  linarith [w.negative.1]

theorem slope (w : Window p s t d) : 0 < p.u ∧ p.u ≤ 1/8 := by
  have pos := mul_pos_of_neg_of_neg w.tiny.2 w.negative.2
  have cap : Cap p.h (1/8) := abs_le.mpr ⟨w.tiny.1,by linarith [w.tiny.2]⟩
  have val := (cap.mul (show Cap p.v 1 from w.toggle_bound)).relax
    (show (1:ℚ)/8*1 ≤ 1/8 by norm_num)
  exact ⟨pos,(abs_le.mp val).2⟩

theorem scale (w : Window p s t d) : q ≠ 0 :=
  w.radix ▸ mul_ne_zero w.slope.1.ne' w.negative.2.ne

theorem range (w : Window p s t d) : 1 ≤ p.top ∧ p.top ≤ 2 := by
  have pos : 0 < 1-p.u := by linarith [w.slope.2]
  exact ⟨(le_div_iff₀ pos).mpr (by linarith [w.slope.1]),
    (div_le_iff₀ pos).mpr (by linarith [w.slope.2])⟩

theorem near (w : Window p s t d) (h : p.Inside s z) :
    let x := d/(t+d-z)
    x ≠ 0 ∧ |x| ≤ 2 ∧ Near s x ∧ z=t+d*(1-1/x) := by
  have pos : 0 < t+d-z := by linarith [w.gap,w.width.1,h.1,le_abs_self z]
  have center : 0 < d/(t+d-z) := div_pos w.width.1 pos
  have upper : d/(t+d-z) ≤ 2 :=
    (div_le_iff₀ pos).mpr (by linarith [w.gap,h.1,le_abs_self z])
  refine ⟨center.ne',by rwa [abs_of_pos center],w.mouth.near w.scale h.2,?_⟩
  have width := w.width.1
  field_simp
  ring

theorem toggleStep (w : Window p s t d) (h : p.Inside s z) : p.Inside s (p.v*z) := by
  have small := (show Cap p.v 1 from w.toggle_bound).mul (show Cap z p.top from h.1)
  have approx := w.toggle.mul (Reads.exact_of h.2.integral)
  exact ⟨small.relax (by simp),h.2.negate.copy (approx.alter (by ring))⟩

theorem resetNear (w : Window p s t d) : Reads s 9 p.u (-q) := by
  have inv := w.toggle.inv (by decide) (by norm_num) (by simp)
  have eq : p.u=q^1*p.v⁻¹ := by
    rw [pow_one,← w.radix,mul_inv_cancel_right₀ w.negative.2.ne]
  rw [eq]
  exact (inv.shift 1).alter (by ring)

theorem diagNear (w : Window p s t d) : Reads s 9 p.h q := by
  have inv := (w.toggle.pow 2).inv (by decide) (by norm_num) (by simp)
  have eq : p.h=q^1*(p.v^2)⁻¹ := by
    have v := w.negative.2.ne
    rw [pow_one,← w.radix,Hinge.u]
    field_simp
  rw [eq]
  exact (inv.shift 1).alter (by ring)

theorem resetStep (w : Window p s t d) (h : p.Inside s z) : p.Inside s (1+p.u*z) := by
  have pos : 0 < 1-p.u := by linarith [w.slope.2]
  have val : 1+p.u*p.top=p.top := by
    unfold Hinge.top
    field_simp
    ring
  have a := Cap.one.add (Cap.mul
    (show Cap p.u p.u from (abs_of_pos w.slope.1).le) (show Cap z p.top from h.1))
  have sign := Signs.next (show Sign 1 from .inl rfl) h.2.shorter.negate
  have line := w.resetNear.mul (Reads.exact_of h.2.integral)
  exact ⟨a.relax val.le,sign.copy (Reads.one.add ((line.lower (by decide)).alter (by ring)))⟩

/-- The leading eight coefficients at the start of an exceptional word. -/
def face (q : ℚ) := series q [1,1,-1,1,-1,1,-1,1]

theorem jumpNear (w : Window p s t d) {y : ℚ} (hy : y ∈ s.ring) :
    Reads s 8 (p.jump (t+d*y)) (face q) := by
  have zero : Reads s 6 d 0 := w.mouth.gain.coarsen (by decide)
    ⟨s.ring.zero_mem,2,by simp,by ring⟩
  have arg := (w.mouth.origin.lower (show 6 ≤ 8 by decide)).add (zero.mul (Reads.exact_of hy))
  have v := ((w.toggle.lower (by decide)).mul arg).shift 2
  have den := ((w.diagNear.pow 2).lower (show 8 ≤ 9 by decide)).mul
    (Reads.exact_of (s.ring.mul_mem w.toggle.integral arg.integral))
  rw [Hinge.jump,mul_assoc _ p.v]
  have result := (Reads.one.add (w.diagNear.lower (by decide))).add (den.trans v)
  refine result.trans ⟨series_mem (by simp),-1-q,s.ring.sub_mem (by simp) s.small,?_⟩
  simp only [series,face]
  ring

theorem jumpStep (w : Window p s t d) {y : ℚ} (hy : y ∈ s.ring) (bound : |y| ≤ 17) :
    p.Inside s (p.jump (t+d*y)) := by
  have span : Cap d (1/16) := by
    unfold Cap
    rw [abs_of_pos w.width.1]
    exact w.width.2
  have val : Cap (t+d*y) 4 := (Cap.add (show Cap t 2 from w.center)
    (span.mul (show Cap y 17 from bound))).relax (by norm_num)
  have small : Cap p.h (1/8) := abs_le.mpr ⟨w.tiny.1,by linarith [w.tiny.2]⟩
  have room := ((small.mul (show Cap p.v 1 from w.toggle_bound)).mul val).relax
    (show (1:ℚ)/8*1*4 ≤ 1 by norm_num)
  have term : Cap (p.h^2*p.v*(t+d*y)) (-p.h) := by
    rw [show p.h^2*p.v*(t+d*y)=p.h*(p.h*p.v*(t+d*y)) by ring]
    exact (Cap.mul (show Cap p.h (-p.h) from (abs_of_neg w.tiny.2).le) room).relax (by simp)
  have realTest : |p.jump (t+d*y)| ≤ 1 := by
    have h := abs_le.mp term
    exact abs_le.mpr ⟨by unfold Hinge.jump; linarith [w.tiny.1],
      by unfold Hinge.jump; linarith [w.tiny.1]⟩
  have sign := series_signs (s := s)
    (xs := [1,1,-1,1,-1,1,-1,1]) (by simp [Sign])
  exact ⟨realTest.trans w.range.1,sign.copy (w.jumpNear hy)⟩

end Window
end MatrixMortality.ReturnHinge
