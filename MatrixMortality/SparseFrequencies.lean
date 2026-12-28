import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.MeanInequalities
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Subset sums from sparse frequency codes

For weights in geometric progression modulo k, record the integer
errors in the rational recurrence on centred representatives.
A short code identifies the frequency. Each nonzero symbol costs
a fixed factor, and successive blocks permute the frequencies.
-/

namespace MatrixMortality.SparseFrequencies

open Finset

/-- Two lists with the same errors cannot start at distinct
representatives in an interval shorter than the denominator power. -/
theorem identify {b d : ℤ} (cop : IsCoprime d b) {x y : ℕ → ℤ} (h : ℕ)
    (narrow : |x 0 - y 0| < d^h)
    (same : ∀ i < h, d*x (i+1) - b*x i = d*y (i+1) - b*y i) : x 0 = y 0 := by
  have steps (i : ℕ) (hi : i ≤ h) : d^i * (x i - y i) = b^i * (x 0 - y 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have step := same i hi
      rw [pow_succ, pow_succ']
      linear_combination d^i * step + b * ih (by omega)
  have dvd : d^h ∣ b^h * (x 0 - y 0) := ⟨_, (steps h le_rfl).symm⟩
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd (cop.pow.dvd_of_dvd_mul_left dvd) narrow)

private theorem productMean {r : ℕ} (pos : 0 < r) (f : Fin r → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∏ i, f i ≤ (∑ i, (f i)^r) / r := by
  have mass : 0 < ∑ _ : Fin r, (1 : ℝ) := by simp [pos]
  have geom := Real.geom_mean_le_arith_mean univ (fun _ => 1) (fun i => f i ^ r)
    (fun _ _ => zero_le_one) mass (fun i _ => pow_nonneg (hf i) r)
  have all := prod_nonneg (s := univ) (fun i _ => hf i)
  simpa [prod_pow, Real.pow_rpow_inv_natCast all pos.ne'] using geom

/-- The total mass for r blocks is bounded by the full weighted
enumerator of codes of length h. No independence is required. -/
theorem mass {α β : Type*} [Fintype α] [Fintype β] {h r : ℕ} (pos : 0 < r)
    (shift : Fin r → Equiv.Perm α) (code : α → Fin h → β) (inj : Function.Injective code)
    (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) (w : β → ℝ) (hw : ∀ b, 0 ≤ w b)
    (cost : ∀ a, f a ^ r ≤ ∏ i, w (code a i)) :
    ∑ a, ∏ j, f (shift j a) ≤ (∑ b, w b)^h := by
  classical
  let g (p : Fin h → β) := ∏ i, w (p i)
  calc
    _ ≤ ∑ a, (∑ j, f (shift j a)^r) / r :=
          sum_le_sum fun _ _ => productMean pos _ fun _ => hf _
    _ = ∑ a, f a^r := by
          rw [← sum_div, sum_comm]
          have perm (j : Fin r) : ∑ a, f (shift j a)^r = ∑ a, f a^r :=
            Equiv.sum_comp (shift j) (fun a => f a^r)
          simp_rw [perm]
          rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
          exact mul_div_cancel_left₀ _ (by exact_mod_cast pos.ne')
    _ ≤ ∑ a, g (code a) := sum_le_sum fun a _ => cost a
    _ = ∑ p ∈ univ.image code, g p := (sum_image inj.injOn).symm
    _ ≤ ∑ p, g p := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun p _ _ => prod_nonneg fun _ _ => hw _
    _ = _ := (Fintype.sum_pow w h).symm

variable {k : ℕ} [NeZero k] {ι : Type*}

private theorem expand (u : ι → ZMod k) (a : ZMod k) (s : Finset ι) :
    ∏ i ∈ s, ZMod.stdAddChar (u i * a) = ZMod.stdAddChar ((∑ i ∈ s, u i)*a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert i s fresh ih =>
    rw [prod_insert fresh, sum_insert fresh, add_mul, AddChar.map_add_eq_mul, ih]

variable [Fintype ι]

private theorem orthogonal (u : ι → ZMod k) (t : ZMod k)
    (miss : ∀ s : Finset ι, ∑ i ∈ s, u i ≠ t) :
    ∑ a, ZMod.stdAddChar (-t*a) * ∏ i, ((ZMod.stdAddChar (u i * a) + 1)/2) = 0 := by
  classical
  simp_rw [prod_div_distrib, prod_add_one, ← mul_div_assoc, mul_sum]
  rw [← sum_div, sum_comm]
  refine div_eq_zero_iff.mpr (.inl (sum_eq_zero fun s _ => ?_))
  have nz : -t + ∑ i ∈ s, u i ≠ 0 := by
    rw [add_comm, ← sub_eq_add_neg]
    exact sub_ne_zero.mpr (miss s)
  simp_rw [expand, ← AddChar.map_add_eq_mul, ← add_mul]
  exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar k nz)

/-- Fourier mass strictly below two forces all residues to occur as
binary subset sums, even when k is composite. -/
theorem cover (u : ι → ZMod k)
    (small : ∑ a, ∏ i, ‖(ZMod.stdAddChar (u i * a) + 1)/2‖ < 2)
    (t : ZMod k) : ∃ s : Finset ι, ∑ i ∈ s, u i = t := by
  classical
  by_contra! miss
  let f (a : ZMod k) := ZMod.stdAddChar (-t*a) * ∏ i, ((ZMod.stdAddChar (u i * a) + 1)/2)
  have zero : f 0 = 1 := by simp [f, AddChar.map_zero_eq_one, one_add_one_eq_two]
  have vanishes : ∑ a, f a = 0 := orthogonal u t miss
  have bound : ∑ a, ‖f a‖ < 2 := by
    simpa only [f, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul, norm_prod]
      using small
  have atZero : (0 : ZMod k) ∈ univ := mem_univ _
  have tail : ∑ a ∈ univ.erase 0, f a = -1 := by
    have total := (add_sum_erase _ f atZero).trans vanishes
    exact eq_neg_of_add_eq_zero_left (by rw [← zero, add_comm]; exact total)
  have lower : 1 ≤ ∑ a ∈ univ.erase 0, ‖f a‖ := by
    simpa only [tail, norm_neg, norm_one] using norm_sum_le (univ.erase 0) f
  have upper : 1 + ∑ a ∈ univ.erase 0, ‖f a‖ < 2 := by
    simpa only [zero, norm_one] using
      (add_sum_erase _ (fun a => ‖f a‖) atZero).trans_lt bound
  linarith only [lower, upper]

end MatrixMortality.SparseFrequencies
