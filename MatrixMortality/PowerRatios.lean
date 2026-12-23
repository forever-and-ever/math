import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Powers of two against powers of three

Even with both exponents in prescribed progressions, every positive
open interval of ratios is hit arbitrarily far out in both exponents.
-/

namespace MatrixMortality.Ferrers

open Real

private theorem independence : Irrational (log 2 / log 3) := by
  have two : 0 < log 2 := log_pos (by norm_num)
  have three : 0 < log 3 := log_pos (by norm_num)
  rintro ⟨q, h⟩
  rw [Rat.cast_def, div_eq_div_iff (by positivity) three.ne'] at h
  have pos : 0 < (q.num:ℝ) * log 3 := h.symm ▸ mul_pos two (by positivity)
  have num : 0 ≤ q.num := by
    exact_mod_cast (pos_of_mul_pos_left pos three.le).le
  have eq : (2:ℝ)^q.den = 3^q.num.toNat := by
    apply log_injOn_pos (by rw [Set.mem_Ioi]; positivity) (by rw [Set.mem_Ioi]; positivity)
    rw [log_pow, log_pow, ← Int.cast_natCast q.num.toNat, Int.toNat_of_nonneg num, h, mul_comm]
  have clash : (2:ℕ)^q.den = 3^q.num.toNat := by exact_mod_cast eq
  have even : Even ((2:ℕ)^q.den) := (by decide : Even (2:ℕ)).pow_of_ne_zero q.den_pos.ne'
  rw [clash] at even
  exact Nat.not_even_iff_odd.mpr (by decide : Odd (3:ℕ)).pow even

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
theorem powerRatios (a b start : ℕ) {m : ℕ} (step : 0 < m) {l h : ℝ}
    (pos : 0 < l) (interval : l < h) :
    ∃ i j : ℕ, start ≤ i ∧ start ≤ j ∧
      l < (2:ℝ)^(m*i+a)/3^(m*j+b) ∧ (2:ℝ)^(m*i+a)/3^(m*j+b) < h := by
  let A := m * log 2
  let B := m * log 3
  let offset : ℝ := (m*start+a:ℕ) * log 2 - (m*start+b:ℕ) * log 3
  have ap : 0 < A := mul_pos (by positivity) (log_pos (by norm_num))
  have bp : 0 < B := mul_pos (by positivity) (log_pos (by norm_num))
  have irr : Irrational (A/B) := by
    unfold A B
    rw [mul_div_mul_left _ _ (by positivity : (m:ℝ) ≠ 0)]
    exact independence
  obtain ⟨t, ht⟩ := exists_nat_gt ((log h - offset)/A)
  have high := (div_lt_iff₀ ap).mp ht
  obtain ⟨n, k, lo, hi⟩ := lift ap bp irr
    (sub_lt_sub_right (log_lt_log pos interval) (offset+t*A)) (by linarith only [high])
  refine ⟨start+t+n, start+k, by omega, by omega, ?_⟩
  have eq : log ((2:ℝ)^(m*(start+t+n)+a)/3^(m*(start+k)+b)) =
      offset+t*A+(n*A-k*B) := by
    rw [log_div (by positivity) (by positivity), log_pow, log_pow]
    unfold offset A B
    push_cast
    ring
  rw [← log_lt_log_iff pos (by positivity), ← log_lt_log_iff (by positivity) (pos.trans interval),
    eq]
  constructor <;> linarith only [lo, hi]

/-- The progression result with rational bounds and arithmetic. -/
theorem rationalPowerRatios (a b start : ℕ) {m : ℕ} (step : 0 < m) {l h : ℚ}
    (pos : 0 < l) (interval : l < h) :
    ∃ i j : ℕ, start ≤ i ∧ start ≤ j ∧
      l < (2:ℚ)^(m*i+a)/3^(m*j+b) ∧ (2:ℚ)^(m*i+a)/3^(m*j+b) < h := by
  obtain ⟨i, j, left, right, lo, hi⟩ := powerRatios a b start step
    (show 0 < (l:ℝ) by exact_mod_cast pos) (Rat.cast_lt.mpr interval)
  refine ⟨i, j, left, right, Rat.cast_lt (K := ℝ) |>.mp ?_, Rat.cast_lt (K := ℝ) |>.mp ?_⟩
  · push_cast
    exact lo
  · push_cast
    exact hi

end MatrixMortality.Ferrers
