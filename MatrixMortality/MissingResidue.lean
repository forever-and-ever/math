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
class probability divided by 4n⁴. For dependent shifts the information
in the two observations together still has a uniform lower bound.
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

/-- Mixture of the laws conditional on the shift. -/
def blend (q : ZMod n → ℝ) (P : ZMod n → ZMod n → ℝ) (x : ZMod n) : ℝ :=
  ∑ i, q i * P i x

/-- Shift each conditional law before mixing. -/
def move (P : ZMod n → ZMod n → ℝ) (i x : ZMod n) : ℝ := P i (x-i)

private def cost (p r : ZMod n → ℝ) (i : ZMod n) :=
  ∑ x, (√(p (x-i)) - √(r x))^2

variable {p q : ZMod n → ℝ} {P : ZMod n → ZMod n → ℝ}

private theorem spread (hp : ∀ i x, 0 ≤ P i x) (hq : ∀ i, 0 ≤ q i) (one : ∑ i, q i = 1) :
    ∑ i, q i * cost (P i) (blend q P) 0 ≤ entropy (blend q P) - ∑ i, q i * entropy (P i) := by
  let r := blend q P
  have line (x : ZMod n) :
      ∑ i, q i * (√(P i x) - √(r x))^2 ≤
        (∑ i, q i * (P i x*log (P i x))) - r x * log (r x) := by
    have hy : 0 ≤ r x := sum_nonneg fun i _ => mul_nonneg (hq i) (hp i x)
    have entry (i : ZMod n) : q i * (√(P i x) - √(r x))^2 ≤
        q i * (P i x*log (P i x) - P i x*log (r x) + (r x-P i x)) := by
      rcases (hq i).eq_or_lt with zero | pos
      · simp [← zero]
      have live (h : 0 < P i x) : 0 < r x :=
        (mul_pos pos h).trans_le (single_le_sum
          (fun j _ => mul_nonneg (hq j) (hp j x)) (mem_univ i))
      exact mul_le_mul_of_nonneg_left (tangent (hp i x) hy live) pos.le
    refine (sum_le_sum fun i _ => entry i).trans_eq ?_
    simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← mul_assoc, ← sum_mul]
    rw [one, one_mul]
    change _ - r x * log (r x) + (r x - r x) = _
    ring
  simp only [cost, sub_zero, mul_sum]
  rw [sum_comm]
  refine (sum_le_sum fun x _ => line x).trans_eq ?_
  rw [sum_sub_distrib, sum_comm]
  simp only [entropy, mul_neg, sum_neg_distrib, ← mul_sum, sub_neg_eq_add]
  exact (sub_eq_add_neg _ _).trans (add_comm _ _)

private theorem shifted (hp : ∀ i x, 0 ≤ P i x) (hq : ∀ i, 0 ≤ q i) (one : ∑ i, q i = 1) :
    ∑ i, q i * cost (P i) (blend q (move P)) i ≤
      entropy (blend q (move P)) - ∑ i, q i * entropy (P i) := by
  have same (i : ZMod n) : entropy (move P i) = entropy (P i) :=
    congrArg Neg.neg (Equiv.sum_comp (Equiv.subRight i) fun x => P i x * log (P i x))
  have estimate := spread (P := move P) (fun i x => hp i (x-i)) hq one
  simpa only [same, cost, sub_zero, move] using estimate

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
    {z i j : ZMod n} (hole : p z = 0) (unit : IsUnit (i-j)) (r : ZMod n → ℝ) :
    (1/(n:ℝ)^2 / 2)^2 ≤ cost p r i ∨ (1/(n:ℝ)^2 / 2)^2 ≤ cost p r j := by
  obtain ⟨x,big⟩ := jump hp one hole unit
  let y := x+i
  have first : y-i = x := add_sub_cancel_right _ _
  have second : y-j = x+(i-j) := add_sub_assoc _ _ _
  have pay (l : ZMod n) : (√(p (y-l)) - √(r y))^2 ≤ cost p r l :=
    single_le_sum (fun k _ => sq_nonneg (√(p (k-l)) - √(r k))) (mem_univ y)
  have close (l : ZMod n) (small : cost p r l < (1/(n:ℝ)^2 / 2)^2) :
      |√(p (y-l)) - √(r y)| < 1/(n:ℝ)^2 / 2 := by
    rw [← sqrt_sq_eq_abs]
    exact (sqrt_lt_sqrt (sq_nonneg _) ((pay l).trans_lt small)).trans_eq
      (sqrt_sq (by positivity))
  by_contra! bad
  have left := (abs_lt.mp (close i bad.1)).1
  have right := (abs_lt.mp (close j bad.2)).2
  rw [first] at left
  rw [second] at right
  linarith

private theorem separate (hp : ∀ x, 0 ≤ p x) (one : ∑ x, p x = 1)
    (hq : ∀ i, 0 ≤ q i) {z : ZMod n} (hole : p z = 0) (s : Finset (ZMod n))
    (apart : ∀ i ∈ s, ∀ j ∉ s, IsUnit (i-j)) (r : ZMod n → ℝ) :
    min (∑ i ∈ s, q i) (∑ j ∈ univ \ s, q j) * (1/(n:ℝ)^2 / 2)^2 ≤
      ∑ i, q i * cost p r i := by
  let fee := (1/(n:ℝ)^2 / 2)^2
  have pay (t : Finset (ZMod n)) (forced : ∀ i ∈ t, fee ≤ cost p r i) :
      (∑ i ∈ t, q i) * fee ≤ ∑ i, q i * cost p r i := by
    rw [sum_mul]
    have nonneg (i : ZMod n) : 0 ≤ q i * cost p r i :=
      mul_nonneg (hq i) (sum_nonneg fun _ _ => sq_nonneg _)
    exact (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (forced i hi) (hq i)).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ t) (fun i _ _ => nonneg i))
  by_cases high : ∀ i ∈ s, fee ≤ cost p r i
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (pay s high)
  obtain ⟨i,hi,small⟩ := not_forall₂.mp high
  have other (j : ZMod n) (hj : j ∈ univ \ s) : fee ≤ cost p r j :=
    (split hp one hole (apart i hi j (mem_sdiff.mp hj).2) r).resolve_left small
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (pay _ other)

/-- A hole forces an entropy increase when both classes have mass. -/
theorem gain (hp : ∀ x, 0 ≤ p x) (one : ∑ x, p x = 1)
    (hq : ∀ i, 0 ≤ q i) (total : ∑ i, q i = 1)
    {z : ZMod n} (hole : p z = 0) (s : Finset (ZMod n))
    (apart : ∀ i ∈ s, ∀ j ∉ s, IsUnit (i-j)) :
    entropy p + min (∑ i ∈ s, q i) (∑ j ∈ univ \ s, q j) * (1/(n:ℝ)^2 / 2)^2 ≤
      entropy (mix p q) := by
  have estimate := shifted (P := fun _ => p) (fun _ => hp) hq total
  rw [← sum_mul, total, one_mul] at estimate
  exact (add_comm _ _).trans_le (le_sub_iff_add_le.mp
    ((separate hp one hq hole s apart (mix p q)).trans estimate))

private theorem via (p r u : ZMod n → ℝ) (i : ZMod n) :
    cost p u i ≤ 2*(cost r p 0 + cost r u i) := by
  have shift : cost r p 0 = ∑ x, (√(r (x-i)) - √(p (x-i)))^2 := by
    simp only [cost, sub_zero]
    exact (Equiv.sum_comp (Equiv.subRight i) fun x => (√(r x) - √(p x))^2).symm
  rw [shift, cost, cost, ← sum_add_distrib, mul_sum]
  exact sum_le_sum fun x _ => by
    nlinarith only [sq_nonneg (2*√(r (x-i)) - √(p (x-i)) - √(u x))]

/-- Even with dependence, the two observations before and after
translation cannot both reveal little about the shift. -/
theorem correlated (hp : ∀ i x, 0 ≤ P i x) (one : ∀ i, ∑ x, P i x = 1)
    (hq : ∀ i, 0 ≤ q i) (total : ∑ i, q i = 1)
    {z : ZMod n} (hole : blend q P z = 0) (s : Finset (ZMod n))
    (apart : ∀ i ∈ s, ∀ j ∉ s, IsUnit (i-j)) :
    min (∑ i ∈ s, q i) (∑ j ∈ univ \ s, q j) * (1/(n:ℝ)^2 / 2)^2 ≤
      2*((entropy (blend q P) - ∑ i, q i * entropy (P i)) +
         (entropy (blend q (move P)) - ∑ i, q i * entropy (P i))) := by
  let p := blend q P
  let u := blend q (move P)
  have nonneg (x : ZMod n) : 0 ≤ p x := sum_nonneg fun i _ => mul_nonneg (hq i) (hp i x)
  have mass : ∑ x, p x = 1 := by
    simp only [p, blend]
    rw [sum_comm]
    simpa only [← mul_sum, one, mul_one] using total
  refine (separate nonneg mass hq hole s apart u).trans ?_
  have bridge (i : ZMod n) :
      q i * cost p u i ≤ 2*(q i * cost (P i) p 0 + q i * cost (P i) u i) := by
    refine (mul_le_mul_of_nonneg_left (via p (P i) u i) (hq i)).trans_eq ?_
    ring
  have estimate := sum_le_sum (s := univ) fun i _ => bridge i
  rw [← mul_sum, sum_add_distrib] at estimate
  exact estimate.trans (mul_le_mul_of_nonneg_left
    (add_le_add (spread hp hq total) (shifted hp hq total)) (by norm_num))

end

end MatrixMortality.MissingResidue
