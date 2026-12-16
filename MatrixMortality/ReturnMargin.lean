import MatrixMortality.ReturnDial

/-!
# Real margins at the digit origin

Factor the sixth power out of the difference between the interval endpoint
and the center before estimating it. This also bounds the separation of
the two points controlling the trace.
-/

namespace MatrixMortality.ReturnHinge.Dial.Fit

variable {q : ℚ} {s : Place q} {g : Dial q}

theorem sixth (f : g.Fit s) : 0 < q^6 ∧ q^6 ≤ 1/100000 := by
  have cap := (show Cap q (1/1000) from f.size).pow 6
  exact ⟨lt_of_le_of_ne (by positivity) (pow_ne_zero 6 f.sign.ne).symm,
    (abs_le.mp (cap.relax (by norm_num))).2⟩

theorem width (f : g.Fit s) : q^6/2 ≤ g.d ∧ g.d ≤ 1/10000 := by
  have lower : 1 ≤ g.v^2-g.v := by nlinarith [f.negative.2]
  have upper : g.v^2-g.v ≤ 2 := (abs_le.mp
    (((f.cap.pow 2).sub f.cap).relax (by norm_num))).2
  unfold d
  constructor
  · calc q^6/2
      _ = q^6*1*(1/2) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left lower f.sixth.1.le) f.gain.1
        (by norm_num) (by positivity)
  · have a := mul_le_mul f.sixth.2 upper (by linarith) (by norm_num)
    exact (mul_le_mul a f.gain.2 (by linarith [f.gain.1]) (by norm_num)).trans (by norm_num)

theorem dpos (f : g.Fit s) : 0 < g.d :=
  (div_pos f.sixth.1 (by norm_num : (0:ℚ) < 2)).trans_le f.width.1

theorem edge_bounds (f : g.Fit s) : -(2:ℚ) ≤ g.edge ∧ g.edge ≤ -(1/2) := by
  have edge := abs_le.mp f.edge
  constructor <;> linarith

theorem edge_ne (f : g.Fit s) : g.edge ≠ 0 := by linarith [f.edge_bounds.2]

theorem top (f : g.Fit s) : 1 ≤ g.device.top ∧ g.device.top ≤ 101/100 := by
  rw [Hinge.top,f.slope]
  have pos : 0 < 1-g.u := by linarith [f.reset.2]
  exact ⟨(le_div_iff₀ pos).mpr (by linarith [f.reset.1]),
    (div_le_iff₀ pos).mpr (by linarith [f.reset.2])⟩

private def slack (g : Dial q) :=
  (q^2*g.mask*(1-g.v)*(1+g.v^2+g.v^4)*g.device.top +
    (g.device.top-g.v^2)-q*g.device.top)/(1-q^7) + (g.v^2-g.v)*g.base

private theorem factor (f : g.Fit s) : g.device.top-g.t=q^6*slack g := by
  have nz : 1-g.u ≠ 0 := by linarith [f.reset.2]
  have den : 1-q^7 ≠ 0 := by linarith [Odd.pow_neg (by decide : Odd 7) f.sign]
  have t : q^8*g.mask=g.v+1 := by rw [v]; ring
  have main : (1-g.u)*(1-q^7)*g.zero = 1-g.u^6+g.u^6*g.v^2*(1-g.u) := by
    unfold zero
    rw [mul_assoc,mul_div_cancel₀ _ den]
    ring
  rw [center_formula f,slack,Hinge.top,f.slope]
  field_simp
  have h : g.u^6*g.v^6=q^6 := by rw [← mul_pow,f.product]
  linear_combination -g.v^6 * main + (1-g.v^2*(1-g.u)) * h -
    (1-g.v)*(1+g.v^2+g.v^4) * t

private theorem estimate (f : g.Fit s) : Cap (slack g) (1/4) := by
  have topBound : Cap g.device.top 2 := abs_le.mpr
    ⟨by linarith [f.top.1],by linarith [f.top.2]⟩
  have near : Cap (g.device.top-g.v^2) (1/20) := by
    have upper := (abs_le.mp (f.cap.pow 2)).2
    exact abs_le.mpr ⟨by linarith [f.top.1],by nlinarith [f.top.2,f.negative.2]⟩
  have q0 : Cap q (1/1000) := f.size
  have mask : Cap g.mask 2 := (abs_of_pos f.mask.1).le.trans f.mask.2
  have v0 := f.cap
  have even := (Cap.one.add (v0.pow 2)).add (v0.pow 4)
  have small := ((((q0.pow 2).mul mask).mul (Cap.one.sub v0)).mul even).mul topBound
  have den : Cap (1-q^7)⁻¹ 1 := by
    have pos : 1 ≤ 1-q^7 := by linarith [Odd.pow_neg (by decide : Odd 7) f.sign]
    unfold Cap
    rw [abs_inv,abs_of_pos (by linarith)]
    exact inv_le_one_of_one_le₀ pos
  have base := ((v0.pow 2).sub v0).mul (show Cap g.base (1/100) from f.base)
  exact ((((small.add near).sub (q0.mul topBound)).div den).add base).relax (by norm_num)

theorem close (f : g.Fit s) : |g.device.top-g.t| ≤ q^6/4 := by
  rw [f.factor,abs_mul,abs_of_pos f.sixth.1,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left f.estimate f.sixth.1.le

theorem gap (f : g.Fit s) : g.device.top ≤ g.t+g.d/2 := by
  linarith [(abs_le.mp f.close).2,f.width.1]

theorem center (f : g.Fit s) : 0 < g.t ∧ |g.t| ≤ 2 := by
  have near := abs_le.mp f.close
  have pos : 0 < g.t := by linarith [f.top.1,f.sixth.2]
  exact ⟨pos,by rw [abs_of_pos pos]; linarith [f.top.2,f.sixth.2]⟩

end MatrixMortality.ReturnHinge.Dial.Fit
