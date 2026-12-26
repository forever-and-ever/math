import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Two contractions running in opposite directions

At a fixed block length each coarse cell, together with the block,
determines a finer cell up to bounded ambiguity. In the reverse
direction the other coordinate gives the same estimate. When the
joint entropy corrections at the two ends have the same limit,
the sum of the resolution entropies grows sublinearly.
-/

namespace MatrixMortality.Counterflow

open Finset Filter Real
open scoped Topology

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Entropy in nats. A zero mass contributes zero. -/
noncomputable def entropy (p : ι → ℝ) := -∑ i, p i * log (p i)

private theorem share {x r c k : ℝ} (hx : 0 < x) (hr : x ≤ r) (hc : x ≤ c)
    (hk : 0 < k) :
    x * log r - x * log k - x * log c ≤ r / k - x := by
  have pos := hx.trans_le hr
  have pay := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (div_pos (div_pos pos hk) hx)) hx.le
  rw [log_div (div_pos pos hk).ne' hx.ne', log_div pos.ne' hk.ne'] at pay
  have rate : x * (r / k / x - 1) = r / k - x := by
    rw [mul_sub, mul_div_cancel₀ _ hx.ne', mul_one]
  rw [rate] at pay
  linarith only [pay, mul_le_mul_of_nonneg_left (log_le_log hx hc) hx.le]

private theorem row {p c : κ → ℝ} {k : ℝ} (hp : ∀ j, 0 ≤ p j) (hc : ∀ j, p j ≤ c j)
    (hk : 0 < k) (width : (#{j | 0 < p j} : ℝ) ≤ k) :
    (∑ j, p j) * log (∑ j, p j) - (∑ j, p j) * log k ≤ ∑ j, p j * log (c j) := by
  let r := ∑ j, p j
  have total : 0 ≤ r := sum_nonneg fun j _ => hp j
  have charged : (∑ j with 0 < p j, p j) = r :=
    sum_filter_of_ne fun j _ h => (hp j).lt_of_ne h.symm
  have billed : (∑ j with 0 < p j, p j * log (c j)) = ∑ j, p j * log (c j) :=
    sum_filter_of_ne fun j _ h => (hp j).lt_of_ne (left_ne_zero_of_mul h).symm
  have budget : (#{j | 0 < p j} : ℝ) * (r/k) ≤ r := by
    calc
      _ ≤ k * (r/k) := mul_le_mul_of_nonneg_right width (div_nonneg total hk.le)
      _ = r := mul_div_cancel₀ _ hk.ne'
  have pay := sum_le_sum (s := {j | 0 < p j}) fun j hj =>
    share (mem_filter.mp hj).2 (single_le_sum (fun i _ => hp i) (mem_univ j)) (hc j) hk
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, billed,
    sum_sub_distrib, sum_const, nsmul_eq_mul, charged] at pay
  change r * log r - r * log k ≤ _
  linarith only [pay, budget]

/-- A joint table with at most k outputs per input can increase the
entropy of the observation by at most log k. -/
theorem transfer (p : ι → κ → ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (total : ∑ i, ∑ j, p i j = 1) {k : ℝ} (hk : 0 < k)
    (width : ∀ i, (#{j | 0 < p i j} : ℝ) ≤ k) :
    entropy (fun j => ∑ i, p i j) ≤ entropy (fun i => ∑ j, p i j) + log k := by
  have bound (i : ι) (j : κ) : p i j ≤ ∑ a, p a j :=
    single_le_sum (fun a _ => hp a j) (mem_univ i)
  have pay := sum_le_sum (s := univ) fun i _ => row (hp i) (bound i) hk (width i)
  rw [sum_sub_distrib, ← sum_mul, total, one_mul, sum_comm (s := univ) (t := univ)
    (f := fun i j => p i j * log (∑ a, p a j))] at pay
  simp only [← sum_mul] at pay
  unfold entropy
  linarith only [pay]

private theorem envelope (H : ℕ → ℝ) (pos : ∀ n, 0 ≤ H n) {m : ℕ} (hm : 0 < m)
    {r : ℝ} (hr : 0 < r) (step : ∀ᶠ n in atTop, H (n+m) ≤ H n + m*r) :
    ∃ K, ∀ n, H n ≤ K + n*r := by
  obtain ⟨N, cut⟩ := eventually_atTop.mp step
  refine ⟨∑ i ∈ range (N+m), H i, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases short : n < N+m
    · have bound := single_le_sum (fun i _ => pos i) (mem_range.mpr short)
      exact bound.trans (le_add_of_nonneg_right (by positivity))
    · have small := ih (n-m) (by omega)
      have next := cut (n-m) (by omega)
      rw [Nat.sub_add_cancel (by omega : m ≤ n)] at next
      rw [Nat.cast_sub (by omega : m ≤ n)] at small
      linarith only [small, next]

/-- The two observations use opposite ends of a block. Their summed
conditional entropies approach the same limit in either order. The
cost c of the two cell covers does not depend on the resolution gain m. -/
theorem balance (H : ℕ → ℝ) (pos : ∀ n, 0 ≤ H n) (c : ℝ)
    (cover : ∀ m : ℕ, 0 < m → ∃ (u v : ℕ → ℝ) (t : ℝ),
      Tendsto u atTop (𝓝 t) ∧ Tendsto v atTop (𝓝 t) ∧
      ∀ n, H (n+m) + u (n+m) ≤ H n + v n + c) :
    Tendsto (fun n => H n / n) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have half : 0 < ε/2 := by positivity
  obtain ⟨m, size⟩ := exists_nat_gt (max 0 ((c+1)/(ε/2)))
  obtain ⟨posm, scale⟩ := max_lt_iff.mp size
  have hm : 0 < m := by exact_mod_cast posm
  obtain ⟨u,v,t,hu,hv,h⟩ := cover m hm
  have drift : ∀ᶠ n in atTop, H (n+m) ≤ H n + m*(ε/2) := by
    obtain ⟨N, low⟩ := eventually_atTop.mp (hu.eventually_const_lt
      (show t-1/2 < t by linarith))
    filter_upwards [eventually_ge_atTop N,
      hv.eventually_lt_const (show t < t+1/2 by linarith)] with n hn hn'
    linarith only [h n, low (n+m) (by omega), hn', (div_lt_iff₀ half).mp scale]
  obtain ⟨K, bound⟩ := envelope H pos hm half drift
  obtain ⟨N, large⟩ := exists_nat_gt (max 0 (K/(ε/2)))
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨npos, offset⟩ := max_lt_iff.mp (large.trans_le (Nat.cast_le.mpr hn))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (pos n) npos.le)]
  exact (div_lt_iff₀ npos).mpr (by linarith only [bound n, (div_lt_iff₀ half).mp offset])

open Matrix

/-- Transverse column to a row, or transverse row to a column. -/
def turn {R : Type*} [CommRing R] (x : Fin 2 → R) : Fin 2 → R := ![-x 1, x 0]

/-- Recover a product from its action on a column, its pullback of
a terminal row and its determinant. The pairing fixes the scale. -/
theorem reconstruct {R : Type*} [CommRing R] (W : Matrix (Fin 2) (Fin 2) R)
    (x y : Fin 2 → R) (unit : y ⬝ᵥ (W *ᵥ x) = 1) :
    W = vecMulVec (W *ᵥ x) (y ᵥ* W) + W.det • vecMulVec (turn y) (turn x) := by
  have norm : y 0 * (W 0 0 * x 0 + W 0 1 * x 1) +
      y 1 * (W 1 0 * x 0 + W 1 1 * x 1) = 1 := by
    simpa only [dotProduct, mulVec, Fin.sum_univ_two] using unit
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [vecMulVec_apply, vecMul, mulVec, dotProduct, Fin.sum_univ_two, turn, det_fin_two] <;>
    linear_combination -W _ _ * norm

end MatrixMortality.Counterflow
