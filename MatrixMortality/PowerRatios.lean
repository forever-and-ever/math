import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Ratios of independent powers

Even with both exponents in prescribed progressions, every positive
open interval of ratios is hit arbitrarily far out in both exponents.
-/

namespace MatrixMortality.Ferrers

open Real

/-- Two integer bases have no positive powers in common. -/
def Apart (u v : ℕ) : Prop := ∀ i j : ℕ, 0 < i → 0 < j → u^i ≠ v^j

private theorem independence {u v : ℕ} (big : 1 < u) (wide : 1 < v) (apart : Apart u v) :
    Irrational (log u / log v) := by
  have one : 1 < (u:ℝ) := by exact_mod_cast big
  have two : 1 < (v:ℝ) := by exact_mod_cast wide
  have left := log_pos one
  have right := log_pos two
  rintro ⟨q, h⟩
  rw [Rat.cast_def, div_eq_div_iff (by positivity) right.ne'] at h
  have pos : 0 < (q.num:ℝ) * log v := h.symm ▸ mul_pos left (by positivity)
  have num : 0 < q.num := by exact_mod_cast pos_of_mul_pos_left pos right.le
  have eq : (u:ℝ)^q.den = v^q.num.toNat := by
    apply log_injOn_pos (by rw [Set.mem_Ioi]; positivity) (by rw [Set.mem_Ioi]; positivity)
    rw [log_pow, log_pow, ← Int.cast_natCast q.num.toNat, Int.toNat_of_nonneg num.le, h, mul_comm]
  exact apart q.den q.num.toNat q.den_pos (by omega) (by exact_mod_cast eq)

private theorem lift {a b l h : ℝ} (ap : 0 < a) (bp : 0 < b)
    (irr : Irrational (a/b)) (interval : l < h) (negative : h < 0) :
    ∃ n k : ℕ, l < n*a-k*b ∧ n*a-k*b < h := by
  let _ : Fact (0 < b) := ⟨bp⟩
  have dense : DenseRange (fun n : ℕ => n • (a : AddCircle b)) :=
    (denseRange_zsmul_iff_nsmul (G := AddCircle b)).mp
      (AddCircle.denseRange_zsmul_coe_iff.mpr irr)
  rw [DenseRange, ← QuotientAddGroup.dense_preimage_mk] at dense
  obtain ⟨x, ⟨n, same⟩, lo, hi⟩ := dense.exists_between interval
  have aligned : ((n • a : ℝ) : AddCircle b) = (x : AddCircle b) :=
    (QuotientAddGroup.mk_nsmul _ _ _).trans same
  obtain ⟨z, eq⟩ := AddSubgroup.mem_zmultiples_iff.mp
    (QuotientAddGroup.eq_iff_sub_mem.mp aligned)
  rw [zsmul_eq_mul, nsmul_eq_mul] at eq
  have nonneg : 0 ≤ z := by
    have pos : 0 < (z:ℝ)*b := by rw [eq]; exact sub_pos.mpr ((hi.trans negative).trans_le
      (by positivity))
    exact_mod_cast (pos_of_mul_pos_left pos bp.le).le
  refine ⟨n, z.toNat, ?_⟩
  rw [← Int.cast_natCast z.toNat, Int.toNat_of_nonneg nonneg, eq, sub_sub_cancel]
  exact ⟨lo, hi⟩

/-- Independent progressions of exponents hit any positive open interval of ratios. -/
theorem realRatios {u v : ℝ} (big : 1 < u) (wide : 1 < v)
    (indep : Irrational (log u / log v))
    (a b start : ℕ) {m : ℕ} (step : 0 < m) {l h : ℝ}
    (pos : 0 < l) (interval : l < h) :
    ∃ i j : ℕ, start ≤ i ∧ start ≤ j ∧
      l < u^(m*i+a)/v^(m*j+b) ∧ u^(m*i+a)/v^(m*j+b) < h := by
  let A := m * log u
  let B := m * log v
  let offset : ℝ := (m*start+a:ℕ) * log u - (m*start+b:ℕ) * log v
  have ap : 0 < A := mul_pos (by positivity) (log_pos big)
  have bp : 0 < B := mul_pos (by positivity) (log_pos wide)
  have irr : Irrational (A/B) := by
    unfold A B
    rw [mul_div_mul_left _ _ (by positivity : (m:ℝ) ≠ 0)]
    exact indep
  obtain ⟨t, ht⟩ := exists_nat_gt ((log h - offset)/A)
  have high := (div_lt_iff₀ ap).mp ht
  obtain ⟨n, k, lo, hi⟩ := lift ap bp irr
    (sub_lt_sub_right (log_lt_log pos interval) (offset+t*A)) (by linarith only [high])
  refine ⟨start+t+n, start+k, by omega, by omega, ?_⟩
  have eq : log (u^(m*(start+t+n)+a)/v^(m*(start+k)+b)) =
      offset+t*A+(n*A-k*B) := by
    rw [log_div (by positivity) (by positivity), log_pow, log_pow]
    unfold offset A B
    push_cast
    ring
  rw [← log_lt_log_iff pos (by positivity), ← log_lt_log_iff (by positivity) (pos.trans interval),
    eq]
  constructor <;> linarith only [lo, hi]

private theorem natRatios {u v : ℕ} (big : 1 < u) (wide : 1 < v) (apart : Apart u v)
    (a b start : ℕ) {m : ℕ} (step : 0 < m) {l h : ℝ}
    (pos : 0 < l) (interval : l < h) :
    ∃ i j : ℕ, start ≤ i ∧ start ≤ j ∧
      l < (u:ℝ)^(m*i+a)/(v:ℝ)^(m*j+b) ∧ (u:ℝ)^(m*i+a)/(v:ℝ)^(m*j+b) < h :=
  realRatios (by exact_mod_cast big) (by exact_mod_cast wide) (independence big wide apart)
    a b start step pos interval

/-- The progression result with rational bounds and arithmetic. -/
theorem independentRatios {u v : ℕ} (big : 1 < u) (wide : 1 < v) (apart : Apart u v)
    (a b start : ℕ) {m : ℕ} (step : 0 < m) {l h : ℚ}
    (pos : 0 < l) (interval : l < h) :
    ∃ i j : ℕ, start ≤ i ∧ start ≤ j ∧
      l < (u:ℚ)^(m*i+a)/(v:ℚ)^(m*j+b) ∧ (u:ℚ)^(m*i+a)/(v:ℚ)^(m*j+b) < h := by
  obtain ⟨i, j, left, right, lo, hi⟩ := natRatios big wide apart a b start step
    (show 0 < (l:ℝ) by exact_mod_cast pos) (Rat.cast_lt.mpr interval)
  refine ⟨i, j, left, right, Rat.cast_lt (K := ℝ) |>.mp ?_, Rat.cast_lt (K := ℝ) |>.mp ?_⟩
  · push_cast
    exact lo
  · push_cast
    exact hi

private theorem separate : Apart 2 3 := by
  intro i j pos _ clash
  have even : Even ((2:ℕ)^i) := (by decide : Even (2:ℕ)).pow_of_ne_zero pos.ne'
  rw [clash] at even
  exact Nat.not_even_iff_odd.mpr (by decide : Odd (3:ℕ)).pow even

/-- Independent progressions of exponents hit any positive open interval of ratios. -/
theorem powerRatios (a b start : ℕ) {m : ℕ} (step : 0 < m) {l h : ℝ}
    (pos : 0 < l) (interval : l < h) :
    ∃ i j : ℕ, start ≤ i ∧ start ≤ j ∧
      l < (2:ℝ)^(m*i+a)/3^(m*j+b) ∧ (2:ℝ)^(m*i+a)/3^(m*j+b) < h := by
  exact natRatios (by decide) (by decide) separate a b start step pos interval

/-- The progression result with rational bounds and arithmetic. -/
theorem rationalPowerRatios (a b start : ℕ) {m : ℕ} (step : 0 < m) {l h : ℚ}
    (pos : 0 < l) (interval : l < h) :
    ∃ i j : ℕ, start ≤ i ∧ start ≤ j ∧
      l < (2:ℚ)^(m*i+a)/3^(m*j+b) ∧ (2:ℚ)^(m*i+a)/3^(m*j+b) < h := by
  exact independentRatios (by decide) (by decide) separate a b start step pos interval

end MatrixMortality.Ferrers
