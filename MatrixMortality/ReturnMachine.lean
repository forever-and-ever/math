import MatrixMortality.ReturnOrigin

/-!
# The seven-place machine at every wait

All obligations for the invariant window follow from the circuit's
low coefficients and its real bounds. In particular no upper limit on
the lengths of the words or on their individual waits is implicit here.
-/

namespace MatrixMortality.ReturnHinge.Dial

open ReturnFamily

/-- Scaled numerator of the trace. -/
def torque {q : ℚ} (g : Dial q) :=
  g.edge*(g.device.k-g.h*g.device.c)

namespace Fit

variable {q : ℚ} {s : Place q} {g : Dial q}

theorem gap_ne (f : g.Fit s) : g.device.k ≠ g.device.c := by
  have nz := mul_ne_zero f.vneg.ne f.dpos.ne'
  have a := f.edge_ne
  have different : 1+g.edge ≠ 1-1/g.edge := by
    intro eq
    have scaled := congrArg (g.edge * ·) eq
    field_simp at scaled
    nlinarith [sq_nonneg g.edge]
  exact fun eq => different (mul_left_cancel₀ nz (add_left_cancel eq))

theorem torque_eq (f : g.Fit s) :
    g.torque = g.edge*((1-g.h)*g.v*g.t-1 +
      g.v*g.d*(1+g.edge-g.h*(1-1/g.edge))) := by
  change g.edge*(g.mark _-g.h*g.mark _) = _
  unfold mark
  linear_combination -g.edge * f.intercept

theorem torque_size (f : g.Fit s) : 1/4 ≤ |g.torque| := by
  have small : Cap g.h (1/8) := abs_le.mpr ⟨f.diagonal.1,by linarith [f.diagonal.2]⟩
  have edge : Cap g.edge 2 := abs_le.mpr
    ⟨f.edge_bounds.1,by linarith [f.edge_bounds.2]⟩
  have inv : Cap g.edge⁻¹ 2 := by
    have ge : 1/2 ≤ |g.edge| := by linarith [f.edge_bounds.2,neg_le_abs g.edge]
    unfold Cap
    rw [abs_inv,inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have term := (Cap.one.add edge).sub (small.mul (Cap.one.sub (Cap.one.div inv)))
  have width : Cap g.d (1/10000) := (abs_of_pos f.dpos).le.trans f.width.2
  have err := (abs_le.mp ((f.cap.mul width).mul term)).2
  have sign := mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (show 0 < 1-g.h by linarith [f.diagonal.2]) f.vneg) f.center.1
  rw [f.torque_eq,abs_mul]
  have first : 1/2 ≤ |g.edge| := by linarith [f.edge_bounds.2,neg_le_abs g.edge]
  refine (show (1:ℚ)/4 ≤ 1/2*(1/2) by norm_num).trans
    (mul_le_mul first ?_ (by norm_num) (abs_nonneg _))
  exact le_trans (by linarith only [err,sign]) (neg_le_abs _)

theorem torque_ne (f : g.Fit s) : g.torque ≠ 0 :=
  abs_pos.mp (lt_of_lt_of_le (by norm_num) f.torque_size)

theorem trace_eq (f : g.Fit s) : g.device.theta = g.torque/(g.v*g.d) := by
  have gap := sub_ne_zero.mpr f.gap_ne
  have a := f.edge_ne
  have v := f.vneg.ne
  have d := f.dpos.ne'
  change (1+g.edge^2)*((g.device.k-g.h*g.device.c)/(g.device.k-g.device.c)) =
    g.edge*(g.device.k-g.h*g.device.c)/(g.v*g.d)
  have edge : (g.device.k-g.device.c)*g.edge = (1+g.edge^2)*(g.v*g.d) := by
    change (g.mark _ - g.mark _)*g.edge = _
    unfold mark
    field_simp
    ring
  field_simp
  linear_combination -(g.device.k-g.h*g.device.c)*edge

theorem narrow (f : g.Fit s) : g.device.Narrow := by
  have inv : Cap g.torque⁻¹ 4 := by
    unfold Cap
    rw [abs_inv,inv_le_comm₀ (abs_pos.mpr f.torque_ne) (by norm_num)]
    linarith [f.torque_size]
  have width : Cap g.d (1/10000) := (abs_of_pos f.dpos).le.trans f.width.2
  refine ⟨f.edge,abs_le.mpr ⟨?_,?_⟩,?_⟩
  · change -1 ≤ g.h
    linarith [f.diagonal.1]
  · change g.h ≤ 1
    linarith [f.diagonal.2]
  · rw [f.trace_eq,inv_div]
    exact ((f.cap.mul width).div inv).relax (by norm_num)

theorem localTorque (f : g.Fit s) : Reads s 1 g.torque 2 := by
  have edge := f.edgeAt.lower (show 1 ≤ 8 by decide)
  have v := f.localV.lower (show 1 ≤ 8 by decide)
  have inv := edge.inv le_rfl (by norm_num) (by simp)
  have tail := (Reads.one.add edge).sub (f.tinyH.mul (Reads.one.sub inv))
  have main := (((Reads.one.sub f.tinyH).mul v).mul f.unitT).sub Reads.one
  rw [f.torque_eq,one_div]
  exact (edge.mul (main.add ((v.mul f.tinyD).mul tail))).alter (by ring)

theorem tuned (f : g.Fit s) : g.device.Tuned s := by
  refine ⟨f.edgeAt,f.localH,?_⟩
  have inv := f.localTorque.inv le_rfl (by norm_num) s.half
  have v := f.localV.lower (show 1 ≤ 8 by decide)
  have w := f.localD.lower (show 7 ≤ 8 by decide)
  rw [f.trace_eq,inv_div,div_eq_mul_inv,mul_comm g.v,mul_assoc]
  exact (w.lead (n := 6) (by simp) (v.mul inv)).alter (by ring)

theorem focus (f : g.Fit s) : g.device.Focus (g.v*g.t-g.b) (g.v*g.d) :=
  ⟨rfl,rfl,mul_ne_zero f.vneg.ne f.dpos.ne',f.edge_ne,by
    rw [f.trace_eq]
    exact div_ne_zero f.torque_ne (mul_ne_zero f.vneg.ne f.dpos.ne'),f.diagonal.2.ne⟩

/-- The finite hypotheses of the all-word invariant. -/
theorem window (f : g.Fit s) : Window g.device s g.t g.d :=
  ⟨f.focus,f.narrow,f.tuned,f.mouth,f.intercept,f.slope ▸ f.product,f.localV,
    ⟨f.negative.1,f.vneg⟩,f.diagonal,f.center.2,⟨f.dpos,by linarith [f.width.2]⟩,f.gap⟩

/-- Mortality is exactly the existence of a path at the marked input. -/
theorem mortal (f : g.Fit s) :
    IsMortal (pairGenerator g.device.clock (g.device.enter*g.device.exitChart)) ↔
      ∃ n, Path g.device s g.t g.d n (g.t+g.d*(1+g.edge)) := f.window.mortal

end Fit
end MatrixMortality.ReturnHinge.Dial
