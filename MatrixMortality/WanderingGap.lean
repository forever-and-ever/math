import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Small gaps cannot wander

The chordal distance on a single inverse branch scales by one
factor at each endpoint. A summable sequence of small gaps would
keep a neighborhood of an endpoint on the same branches forever.
This conflicts with dense points of unbounded accumulated gain.
-/

namespace MatrixMortality.WanderingGap

open Real

variable {X : Type*} [MetricSpace X] {f : X → X} {w : X → ℝ} {δ L : ℝ}

/-- Logarithm of the distance factor at one endpoint, Lipschitz
at the scale on which two points use the same branch. -/
structure Branch (f : X → X) (w : X → ℝ) (δ L : ℝ) : Prop where
  nonneg : 0 ≤ L
  chord : ∀ x y, dist x y ≤ δ → dist (f x) (f y) = dist x y * exp (w x + w y)
  cost : ∀ x y, dist x y ≤ δ → w x - w y ≤ L * dist x y

private theorem debit (h : Branch f w δ L) {x y z : X} (small : dist x y ≤ δ)
    (near : dist x z ≤ dist x y) :
    w z - w x ≤ L * dist x y ∧ w x - w y ≤ L * dist x y := by
  have rev : dist z x ≤ dist x y := (dist_comm z x).le.trans near
  exact ⟨(h.cost z x (rev.trans small)).trans (mul_le_mul_of_nonneg_left rev h.nonneg),
    h.cost x y small⟩

private theorem shadow (h : Branch f w δ L) {x y z : X} {M : ℝ}
    (small : ∀ i : ℕ, dist (f^[i] x) (f^[i] y) ≤ δ)
    (cap : ∀ n : ℕ, ∑ i ∈ Finset.range n, dist (f^[i] x) (f^[i] y) ≤ M)
    (close : dist x z ≤ dist x y * exp (2*L*(0-M))) (n : ℕ) :
    dist (f^[n] x) (f^[n] z) ≤ dist (f^[n] x) (f^[n] y) := by
  let spent (k : ℕ) := ∑ i ∈ Finset.range k, dist (f^[i] x) (f^[i] y)
  have cheap (k : ℕ) : exp (2*L*(spent k - M)) ≤ 1 := by
    have free := sub_nonpos.mpr (show spent k ≤ M from cap k)
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by norm_num) h.nonneg) free)
  have bound (k : ℕ) : dist (f^[k] x) (f^[k] z) ≤
      dist (f^[k] x) (f^[k] y) * exp (2*L*(spent k - M)) := by
    induction k with
    | zero => simpa [spent] using close
    | succ k ih =>
      have near := ih.trans (mul_le_of_le_one_right dist_nonneg (cheap k))
      obtain ⟨a,b⟩ := debit h (small k) near
      have step : spent (k+1) = spent k + dist (f^[k] x) (f^[k] y) :=
        Finset.sum_range_succ _ _
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', h.chord _ _ (near.trans (small k)),
        h.chord _ _ (small k), step]
      refine (mul_le_mul_of_nonneg_right ih (exp_pos _).le).trans ?_
      rw [mul_assoc (dist _ _), mul_assoc (dist _ _), ← exp_add, ← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) dist_nonneg
  exact (bound n).trans (mul_le_of_le_one_right dist_nonneg (cheap n))

/-- For two distinct points remaining within branch distance, the
sum of their separations exceeds every bound. The expansion need
only be unbounded on a dense set. -/
theorem divergence (h : Branch f w δ L)
    (dense : ∀ a : X, ∀ r : ℝ, 0 < r → ∃ z, dist a z < r ∧
      ∀ b : ℝ, ∃ n : ℕ, b < ∑ i ∈ Finset.range n, w (f^[i] z))
    {x y : X} (ne : x ≠ y) (small : ∀ i : ℕ, dist (f^[i] x) (f^[i] y) ≤ δ)
    (M : ℝ) : ∃ n : ℕ, M < ∑ i ∈ Finset.range n, dist (f^[i] x) (f^[i] y) := by
  by_contra! cap
  have pos := dist_pos.mpr ne
  obtain ⟨z, close, growth⟩ := dense x _ (mul_pos pos (exp_pos (2*L*(0-M))))
  have near := shadow h small cap close.le
  let spent (k : ℕ) := ∑ i ∈ Finset.range k, dist (f^[i] x) (f^[i] y)
  let gain (k : ℕ) := ∑ i ∈ Finset.range k, w (f^[i] z)
  have bound (k : ℕ) : dist x y * exp (2*gain k - 3*L*spent k) ≤
      dist (f^[k] x) (f^[k] y) := by
    induction k with
    | zero => simp [gain, spent]
    | succ k ih =>
      obtain ⟨a,b⟩ := debit h (small k) (near k)
      have next : gain (k+1) = gain k + w (f^[k] z) := Finset.sum_range_succ _ _
      have step : spent (k+1) = spent k + dist (f^[k] x) (f^[k] y) :=
        Finset.sum_range_succ _ _
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        h.chord _ _ (small k), next, step]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (exp_pos _).le)
      rw [mul_assoc (dist _ _), ← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) pos.le
  obtain ⟨k, large⟩ := growth ((log (δ / dist x y) + 3*L*M) / 2)
  have lim := (le_div_iff₀' pos).mpr ((bound k).trans (small k))
  have cost : 3*L*spent k ≤ 3*L*M :=
    mul_le_mul_of_nonneg_left (cap k) (mul_nonneg (by norm_num) h.nonneg)
  have lg := log_le_log (exp_pos _) lim
  rw [log_exp] at lg
  exact (not_lt.mpr (show gain k ≤ (log (δ / dist x y) + 3*L*M) / 2 by linarith)) large

end MatrixMortality.WanderingGap
