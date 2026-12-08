import MatrixMortality.RationalBlockMatrices

/-!
# Projective obstruction to three-state unary block returns

At three states an invertible return makes the input and output charts
invertible. A recurrent common line then couples its scalar multiplier to
the determinant. The two head parities in the rational block chart have
different determinant moduli but the same fixed discrepancy direction.
-/

namespace MatrixMortality.RationalBlock

open scoped Matrix

private abbrev Mat := Square (Fin 3) ℚ
private abbrev Vec := Fin 3 → ℚ

private theorem power_line (a : Mat) (v : Vec) (s : ℚ) (eigen : a *ᵥ v = s • v)
    (m : ℕ) : a ^ m *ᵥ v = s ^ m • v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, eigen, Matrix.mulVec_smul, ih, smul_smul,
      pow_succ, mul_comm s]

private theorem line_powers (a : Mat) (v : Vec) (nonzero : v ≠ 0) (m n : ℕ) (s t : ℚ)
    (first : a ^ m *ᵥ v = s • v) (second : a ^ n *ᵥ v = t • v) : s ^ n = t ^ m := by
  refine smul_left_injective ℚ nonzero ?_
  change s ^ n • v = t ^ m • v
  rw [← power_line _ _ _ first, ← power_line _ _ _ second, ← pow_mul, ← pow_mul, Nat.mul_comm m n]

private theorem read_gap (a x y : Mat) (v : Vec) (k : ℕ) (s : ℚ)
    (xfix : x *ᵥ v = v) (yfix : y *ᵥ v = v) (returns : a ^ k * x = s • y) :
    a ^ k *ᵥ v = s • v ∧ a.det ^ k * x.det = s ^ 3 * y.det := by
  constructor
  · calc
      a ^ k *ᵥ v = (a ^ k * x) *ᵥ v := by rw [← Matrix.mulVec_mulVec, xfix]
      _ = s • v := by rw [returns, Matrix.smul_mulVec, yfix]
  · simpa only [Matrix.det_mul, Matrix.det_pow, Matrix.det_smul, Fintype.card_fin] using
      congrArg Matrix.det returns

/-- Once a positive-length power moves between two normalized returns of
equal positive determinant, any other forward gap between normalized
returns preserves positive determinant. The two gaps need not overlap. -/
theorem unary_determinant_rigidity (a x y z w : Square (Fin 3) ℚ) (v : Fin 3 → ℚ)
    (m n : ℕ) (s t : ℚ) (hm : m ≠ 0) (ht : t ≠ 0) (hv : v ≠ 0)
    (hx : 0 < x.det) (hz : 0 < z.det) (hw : 0 < w.det) (repeatDet : y.det = x.det)
    (xfix : x *ᵥ v = v) (yfix : y *ᵥ v = v) (zfix : z *ᵥ v = v) (wfix : w *ᵥ v = v)
    (first : a ^ m * x = s • y) (second : a ^ n * z = t • w) : z.det = w.det := by
  obtain ⟨em, dm⟩ := read_gap a x y v m s xfix yfix first
  obtain ⟨en, dn⟩ := read_gap a z w v n t zfix wfix second
  have same := line_powers a v hv m n s t em en
  have detm : a.det ^ m = s ^ 3 := mul_right_cancel₀ hx.ne' (repeatDet ▸ dm)
  have powers : (a.det ^ n) ^ m = (t ^ 3) ^ m := by
    rw [← pow_mul, Nat.mul_comm n m, pow_mul, detm, ← pow_mul, Nat.mul_comm 3 n,
      pow_mul, same, ← pow_mul, Nat.mul_comm m 3, pow_mul]
  have scaled := congrArg (· ^ m) dn
  rw [mul_pow, mul_pow, powers] at scaled
  exact (pow_left_inj₀ hz.le hw.le hm).mp
    (mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero 3 ht)) scaled)

private def anchor : Vec := ![1, 0, 0]

private theorem commit_fix (w : Weights ℚ) (n : ℕ) (h : TagLetter) :
    w.commit (n : ℚ) h *ᵥ anchor = anchor := by
  ext i
  fin_cases i <;> simp [Weights.commit, anchor, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private theorem commit_det (w : Weights ℚ) (n : ℕ) (h : TagLetter) :
    (w.commit (n : ℚ) h).det = w.stride * w.place h := by
  simp [Matrix.det_fin_three, Weights.commit]

private theorem advance (o a : Mat) (unit : IsUnit o.det) (k : ℕ) :
    (o * a * o⁻¹) ^ k * o = o * a ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_assoc, Matrix.mul_assoc (o * a), Matrix.nonsing_inv_mul _ unit,
      Matrix.mul_one, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, pow_succ]

private theorem shifted (o a j x y : Mat) (unit : IsUnit o.det) (i k : ℕ) (c d : ℚ)
    (hc : c ≠ 0) (baseReturn : o * a ^ i * j = c • x)
    (nextReturn : o * a ^ (i+k) * j = d • y) :
    (o * a * o⁻¹) ^ k * x = (d/c) • y := by
  have step : c • ((o * a * o⁻¹) ^ k * x) = d • y := by
    rw [← Matrix.mul_smul, ← baseReturn, ← Matrix.mul_assoc, ← Matrix.mul_assoc, advance o a unit,
      Matrix.mul_assoc o, ← pow_add, Nat.add_comm k i, nextReturn]
  have divide := congrArg (fun b : Mat => c⁻¹ • b) step
  simpa [smul_smul, hc, div_eq_inv_mul] using divide

private theorem clock_gap (a j o x y z w : Mat) (v : Vec) (hv : v ≠ 0)
    (i m k n : ℕ) (hm : m ≠ 0) (c d e f : ℚ) (hc : c ≠ 0) (he : e ≠ 0) (hf : f ≠ 0)
    (hx : 0 < x.det) (hz : 0 < z.det) (hw : 0 < w.det) (same : y.det = x.det)
    (xfix : x *ᵥ v = v) (yfix : y *ᵥ v = v) (zfix : z *ᵥ v = v) (wfix : w *ᵥ v = v)
    (xret : o * a ^ i * j = c • x) (yret : o * a ^ (i+m) * j = d • y)
    (zret : o * a ^ k * j = e • z) (wret : o * a ^ (k+n) * j = f • w) : z.det = w.det := by
  have det := congrArg Matrix.det xret
  simp only [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin] at det
  have unit : IsUnit o.det := by
    refine isUnit_iff_ne_zero.mpr fun zero => ?_
    rw [zero, zero_mul, zero_mul] at det
    exact (mul_ne_zero (pow_ne_zero _ hc) hx.ne') det.symm
  exact unary_determinant_rigidity _ x y z w v m n (d/c) (f/e) hm (div_ne_zero hf he) hv
    hx hz hw same xfix yfix zfix wfix
    (shifted o a j x y unit i m c d hc xret yret)
    (shifted o a j z w unit k n e f he zret wret)

private theorem three_returns (a j o x y z : Mat) (v : Vec) (hv : v ≠ 0)
    (i m k : ℕ) (hm : m ≠ 0) (c d e : ℚ) (hc : c ≠ 0) (he : e ≠ 0)
    (hx : 0 < x.det) (hz : 0 < z.det) (same : y.det = x.det)
    (xfix : x *ᵥ v = v) (yfix : y *ᵥ v = v) (zfix : z *ᵥ v = v)
    (xret : o * a ^ i * j = c • x) (yret : o * a ^ (i+m) * j = d • y)
    (zret : o * a ^ k * j = e • z) : x.det = z.det := by
  rcases le_total i k with after | before
  · obtain ⟨gap, rfl⟩ := Nat.exists_eq_add_of_le after
    exact clock_gap a j o x y x z v hv i m i gap hm c d c e hc hc he hx hx hz same
      xfix yfix xfix zfix xret yret xret zret
  · obtain ⟨gap, rfl⟩ := Nat.exists_eq_add_of_le before
    exact (clock_gap a j o x y z x v hv _ m k gap hm c d e c hc he hc hx hz hx same
      xfix yfix zfix xfix xret yret zret xret).symm

/-- Two even-head data maps at distinct waits and one odd-head map at an
arbitrary wait do not fit any three-state unary realization, even up to
independent nonzero scalars. Neither boundary chart is prescribed. -/
theorem no_three_state_block_returns (w : Weights ℚ) (a j o : Square (Fin 3) ℚ)
    (i m k p q r : ℕ) (c d e : ℚ) (hm : m ≠ 0)
    (hc : c ≠ 0) (he : e ≠ 0) (stride : 0 < w.stride)
    (even : 0 < w.place .b) (odd : 0 < w.place .c) (distinct : w.place .b ≠ w.place .c)
    (first : o * a ^ i * j = c • w.commit (p : ℚ) .b)
    (again : o * a ^ (i+m) * j = d • w.commit (q : ℚ) .b)
    (other : o * a ^ k * j = e • w.commit (r : ℚ) .c) : False := by
  have anchor_ne : anchor ≠ 0 := by
    intro zero
    have coord := congrFun zero 0
    norm_num [anchor] at coord
  have rigid := three_returns a j o _ _ _ anchor anchor_ne i m k hm c d e hc he
    (by rw [commit_det]; exact mul_pos stride even)
    (by rw [commit_det]; exact mul_pos stride odd)
    (by rw [commit_det, commit_det])
    (commit_fix w p .b) (commit_fix w q .b) (commit_fix w r .c) first again other
  rw [commit_det, commit_det] at rigid
  exact distinct (mul_left_cancel₀ stride.ne' rigid)

/-- The empty suffix and two distinct even returns as scalar observation rows. -/
def probeRows (w : Weights ℚ) (p q : ℕ) : Square (Fin 3) ℚ :=
  Matrix.of ![w.read₃, w.read₃ ᵥ* w.commit p .b, w.read₃ ᵥ* w.commit q .b]

/-- The empty prefix and the same two even returns as reachable columns. -/
def probeCols (w : Weights ℚ) (p q : ℕ) : Square (Fin 3) ℚ :=
  (Matrix.of ![w.start₃, w.commit p .b *ᵥ w.start₃, w.commit q .b *ᵥ w.start₃])ᵀ

private theorem probes_det (w : Weights ℚ) (p q : ℕ) :
    (probeRows w p q).det = (p - (q : ℚ)) * (w.debt .b + w.stop * (1-w.place .b)) ∧
    (probeCols w p q).det = (p - (q : ℚ)) * w.initialPlace * (w.stride - w.place .b) := by
  constructor
  · simp [probeRows, Matrix.det_fin_three, Weights.read₃, Weights.commit]; ring
  · simp [probeCols, Matrix.det_fin_three, Weights.start₃, Weights.commit]; ring

private theorem probes_unit (b : ℕ) (hb : 0 < b) (initial body : List TagLetter) (p q : ℕ)
    (distinct : p ≠ q) :
    let w := weights b initial body
    IsUnit (probeRows w p q).det ∧ IsUnit (probeCols w p q).det := by
  dsimp only
  rw [(probes_det _ _ _).1, (probes_det _ _ _).2]
  have delta : (p : ℚ) - q ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast distinct)
  have rpos := radix_pos b
  have bound := radix_bound b
  have rlt : radix b < 1 := by linarith
  have scale_pos : 0 < (scale b : ℚ) := by
    unfold scale
    exact_mod_cast pow_pos (den_pos b) b
  have power_lt := pow_lt_one₀ rpos.le rlt hb.ne'
  constructor
  · refine isUnit_iff_ne_zero.mpr (mul_ne_zero delta ?_)
    simp [weights, output, nearyBody, letterValue, digit, value, marker]
    nlinarith [mul_le_mul_of_nonneg_left bound scale_pos.le]
  · refine isUnit_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero delta (pow_pos rpos _).ne') ?_)
    simp [weights, output, nearyBody, base, pow_succ]
    nlinarith [mul_lt_mul_of_pos_right power_lt rpos]

private theorem undo_probes (l r out a inp d : Mat) (n : ℕ) (c : ℚ)
    (hl : IsUnit l.det) (hr : IsUnit r.det)
    (eqn : out * a ^ n * inp = c • (l * d * r)) :
    (l⁻¹ * out) * a ^ n * (inp * r⁻¹) = c • d := by
  calc
    _ = l⁻¹ * (out * a ^ n * inp) * r⁻¹ := by simp only [Matrix.mul_assoc]
    _ = c • d := by
      rw [eqn, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc l,
        Matrix.nonsing_inv_mul_cancel_left _ _ hl, Matrix.mul_nonsing_inv_cancel_right _ _ hr]

/-- Three scalar context tables of the actual tag chart cannot be produced
by three unary states, even at sparse reordered times and up to independent
nonzero scales for the central returns. Each table tests only the empty
word and the two even returns on either side of its central return. -/
theorem no_three_state_scalar_probes (b : ℕ) (hb : 0 < b) (initial body : List TagLetter)
    (nonempty : body ≠ []) (p q r : ℕ) (different : p ≠ q)
    (a out inp : Square (Fin 3) ℚ) (i m k : ℕ) (hm : m ≠ 0) (c d e : ℚ)
    (hc : c ≠ 0) (he : e ≠ 0) :
    let w := weights b initial body
    let table := fun (n : ℕ) (h : TagLetter) =>
      probeRows w p q * w.commit (n : ℚ) h * probeCols w p q
    ¬ (out * a ^ i * inp = c • table p .b ∧
       out * a ^ (i+m) * inp = d • table q .b ∧
       out * a ^ k * inp = e • table r .c) := by
  dsimp only
  rintro ⟨first, again, other⟩
  let w := weights b initial body
  obtain ⟨left, right⟩ := probes_unit b hb initial body p q different
  have rpos := radix_pos b
  have bound := radix_bound b
  have rlt : radix b < 1 := by linarith
  have length_ne : body.length ≠ 0 := fun zero => nonempty (List.length_eq_zero_iff.mp zero)
  have proper := pow_lt_one₀ rpos.le rlt length_ne
  have distinct : w.place .b ≠ w.place .c := by
    simp [w, weights, output, nearyBody, pow_succ]
    nlinarith [mul_lt_mul_of_pos_right proper rpos]
  exact no_three_state_block_returns w a (inp * (probeCols w p q)⁻¹)
    ((probeRows w p q)⁻¹ * out) i m k p q r c d e hm hc he
    (pow_pos rpos _) (pow_pos rpos _) (pow_pos rpos _) distinct
    (undo_probes _ _ _ _ _ _ _ _ left right first)
    (undo_probes _ _ _ _ _ _ _ _ left right again)
    (undo_probes _ _ _ _ _ _ _ _ left right other)

end MatrixMortality.RationalBlock
