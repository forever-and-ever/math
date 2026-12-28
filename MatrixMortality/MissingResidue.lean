import MatrixMortality.Counterflow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Entropy from a missing residue

On a cycle of size n, suppose p misses one site. Split a random
translation into two classes such that the difference across classes
generates the cycle. The increase in entropy is at least the smaller
class probability divided by 4n⁴.
-/

namespace MatrixMortality.MissingResidue

open Finset Real Counterflow

noncomputable section

private theorem tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (live : 0 < x → 0 < y) :
    (√x - √y)^2 ≤ x*log x - x*log y + (y-x) := by
  rcases hx.eq_or_lt with eq | pos
  · rw [← eq, sqrt_zero, zero_mul, zero_mul, zero_sub, neg_sq, sq_sqrt hy]
    simp
  have yp := live pos
  have xp := sqrt_pos_of_pos pos
  have estimate := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (div_pos (sqrt_pos_of_pos yp) xp)) hx
  rw [log_div (sqrt_pos_of_pos yp).ne' xp.ne', log_sqrt hy, log_sqrt hx] at estimate
  have cost : x*(√y / √x - 1) = √x*√y - x := by
    rw [mul_sub, mul_one, ← mul_div_assoc, (div_eq_iff xp.ne').mpr
      (show x * √y = √x*√y*√x by rw [mul_right_comm, mul_self_sqrt hx])]
  rw [cost] at estimate
  rw [sub_sq, sq_sqrt hx, sq_sqrt hy]
  linarith

variable {n : ℕ} [NeZero n]

/-- Translation by a random residue with law q. -/
def mix (p q : ZMod n → ℝ) (x : ZMod n) : ℝ := ∑ i, q i * p (x-i)

private def cost (p q : ZMod n → ℝ) (i : ZMod n) :=
  ∑ x, (√(p (x-i)) - √(mix p q x))^2

variable {p q : ZMod n → ℝ}

private theorem average (hp : ∀ x, 0 ≤ p x) (hq : ∀ i, 0 ≤ q i) (one : ∑ i, q i = 1) :
    ∑ i, q i * cost p q i ≤ entropy (mix p q) - entropy p := by
  let r := mix p q
  have line (x : ZMod n) :
      ∑ i, q i * (√(p (x-i)) - √(r x))^2 ≤
        (∑ i, q i * (p (x-i)*log (p (x-i)))) - r x * log (r x) := by
    have hy : 0 ≤ r x := sum_nonneg fun i _ => mul_nonneg (hq i) (hp _)
    have entry (i : ZMod n) : q i * (√(p (x-i)) - √(r x))^2 ≤
        q i * (p (x-i)*log (p (x-i)) - p (x-i)*log (r x) + (r x-p (x-i))) := by
      rcases (hq i).eq_or_lt with zero | pos
      · simp [← zero]
      have live (h : 0 < p (x-i)) : 0 < r x :=
        (mul_pos pos h).trans_le (single_le_sum
          (fun j _ => mul_nonneg (hq j) (hp (x-j))) (mem_univ i))
      exact mul_le_mul_of_nonneg_left (tangent (hp _) hy live) pos.le
    refine (sum_le_sum fun i _ => entry i).trans_eq ?_
    simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← mul_assoc, ← sum_mul]
    rw [one, one_mul]
    change _ - r x * log (r x) + (r x - r x) = _
    ring
  have translate (i : ZMod n) : ∑ x, p (x-i)*log (p (x-i)) = ∑ x, p x * log (p x) :=
    Equiv.sum_comp (Equiv.subRight i) fun x => p x * log (p x)
  simp only [cost, mul_sum]
  rw [sum_comm]
  refine (sum_le_sum fun x _ => line x).trans_eq ?_
  rw [sum_sub_distrib, sum_comm]
  simp_rw [← mul_sum, translate]
  rw [← sum_mul, one, one_mul, entropy, entropy]
  exact (neg_sub_neg _ _).symm

private theorem jump (hp : ∀ x, 0 ≤ p x) (one : ∑ x, p x = 1)
    {z d : ZMod n} (hole : p z = 0) (unit : IsUnit d) :
    ∃ x, 1/(n:ℝ)^2 ≤ √(p (x+d)) - √(p x) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have mass : (∑ _ : ZMod n, 1/(n:ℝ)) ≤ ∑ x, p x := by
    rw [one, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one_div, div_self hn.ne']
  obtain ⟨x,_,heavy⟩ := exists_le_of_sum_le univ_nonempty mass
  have bound : 1/(n:ℝ) ≤ √(p x) := by
    have cap : p x ≤ 1 := (single_le_sum (s := univ) (fun i _ => hp i) (mem_univ x)).trans_eq one
    exact heavy.trans (le_sqrt_of_sq_le (by nlinarith [hp x]))
  let k := ((x-z) * (unit.unit⁻¹ : (ZMod n)ˣ).val).val
  have reach : z + k*d = x := by
    rw [show (k : ZMod n) = (x-z) * (unit.unit⁻¹ : (ZMod n)ˣ).val from ZMod.natCast_zmod_val _,
      mul_assoc, show (unit.unit⁻¹ : (ZMod n)ˣ).val * d = 1 from unit.unit.inv_val, mul_one]
    exact add_sub_cancel _ _
  by_contra! flat
  have walk (j : ℕ) : √(p (z+j*d)) ≤ j*(1/(n:ℝ)^2) := by
    induction j with
    | zero => simp [hole]
    | succ j ih =>
      rw [Nat.cast_succ, Nat.cast_succ, add_mul, one_mul, ← add_assoc, add_mul, one_mul]
      linarith only [ih, flat (z+j*d)]
  have short : (k : ℝ) < n := by exact_mod_cast ZMod.val_lt _
  have late := (walk k).trans_lt (mul_lt_mul_of_pos_right short
    (show 0 < 1/(n:ℝ)^2 by positivity))
  rw [reach, show (n:ℝ)*(1/(n:ℝ)^2) = 1/n by field_simp] at late
  exact (not_lt_of_ge bound) late

private theorem split (hp : ∀ x, 0 ≤ p x) (one : ∑ x, p x = 1)
    {z i j : ZMod n} (hole : p z = 0) (unit : IsUnit (i-j)) (q : ZMod n → ℝ) :
    (1/(n:ℝ)^2 / 2)^2 ≤ cost p q i ∨ (1/(n:ℝ)^2 / 2)^2 ≤ cost p q j := by
  obtain ⟨x,big⟩ := jump hp one hole unit
  let y := x+i
  have first : y-i = x := add_sub_cancel_right _ _
  have second : y-j = x+(i-j) := add_sub_assoc _ _ _
  have pay (l : ZMod n) : (√(p (y-l)) - √(mix p q y))^2 ≤ cost p q l :=
    single_le_sum (fun k _ => sq_nonneg (√(p (k-l)) - √(mix p q k))) (mem_univ y)
  have close (l : ZMod n) (small : cost p q l < (1/(n:ℝ)^2 / 2)^2) :
      |√(p (y-l)) - √(mix p q y)| < 1/(n:ℝ)^2 / 2 := by
    rw [← sqrt_sq_eq_abs]
    exact (sqrt_lt_sqrt (sq_nonneg _) ((pay l).trans_lt small)).trans_eq
      (sqrt_sq (by positivity))
  by_contra! bad
  have left := (abs_lt.mp (close i bad.1)).1
  have right := (abs_lt.mp (close j bad.2)).2
  rw [first] at left
  rw [second] at right
  linarith

/-- A hole forces an entropy increase when both classes have mass. -/
theorem gain (hp : ∀ x, 0 ≤ p x) (one : ∑ x, p x = 1)
    (hq : ∀ i, 0 ≤ q i) (total : ∑ i, q i = 1)
    {z : ZMod n} (hole : p z = 0) (s : Finset (ZMod n))
    (apart : ∀ i ∈ s, ∀ j ∉ s, IsUnit (i-j)) :
    entropy p + min (∑ i ∈ s, q i) (∑ j ∈ univ \ s, q j) * (1/(n:ℝ)^2 / 2)^2 ≤
      entropy (mix p q) := by
  let fee := (1/(n:ℝ)^2 / 2)^2
  have pay (t : Finset (ZMod n)) (forced : ∀ i ∈ t, fee ≤ cost p q i) :
      (∑ i ∈ t, q i) * fee ≤ entropy (mix p q) - entropy p := by
    rw [sum_mul]
    have nonneg (i : ZMod n) : 0 ≤ q i * cost p q i := mul_nonneg (hq i)
      (sum_nonneg fun _ _ => sq_nonneg _)
    exact (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (forced i hi) (hq i)).trans
      ((sum_le_sum_of_subset_of_nonneg (subset_univ t) (fun i _ _ => nonneg i)).trans
        (average hp hq total))
  rw [add_comm (entropy p), ← le_sub_iff_add_le]
  by_cases high : ∀ i ∈ s, fee ≤ cost p q i
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (pay s high)
  obtain ⟨i,hi,small⟩ := not_forall₂.mp high
  have other (j : ZMod n) (hj : j ∈ univ \ s) : fee ≤ cost p q j :=
    (split hp one hole (apart i hi j (mem_sdiff.mp hj).2) q).resolve_left small
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (pay _ other)

end

end MatrixMortality.MissingResidue
