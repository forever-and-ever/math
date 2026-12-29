import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Loss on sliding intervals

A dip in the diagonal information profile forces a loss of quadratic
energy on passing from length h to length bh. All translates of the
interval are counted, not just a partition into disjoint intervals.
-/

namespace MatrixMortality.ProfileDip

open Finset

variable {b h n : ℕ} {f : ℕ → ℝ} {ε : ℝ}

private noncomputable def rate (f : ℕ → ℝ) (i k : ℕ) := (f (i+k)-f i)/k

private noncomputable def energy (f : ℕ → ℝ) (n k : ℕ) :=
  ∑ i ∈ range (n+1-k), rate f i k ^ 2

/-- At u the profile plus one unit for each remaining place lies
well below its value at either endpoint. -/
def Dip (f : ℕ → ℝ) (i k : ℕ) (ε : ℝ) : Prop :=
  ∃ u ≤ k, f (i+u) - f i + (k:ℝ) - u + ε*k ≤ min (k:ℝ) (f (i+k)-f i)

private theorem increments (f : ℕ → ℝ) (i q : ℕ) (hh : 0 < h) :
    (∑ j ∈ range q, rate f (i+j*h) h) * h = f (i+q*h)-f i := by
  rw [sum_mul]
  refine (sum_congr rfl (g := fun j => f (i+(j+1)*h) - f (i+j*h)) ?_).trans ?_
  · intro j _
    rw [rate, div_mul_cancel₀ _ (by positivity), Nat.succ_mul, add_assoc]
  simpa only [zero_mul, add_zero] using sum_range_sub (fun j => f (i+j*h)) q

private theorem fall (mono : Monotone f) (hb : 0 < b) (hh : 0 < h)
    (pos : 0 < ε) (fine : 4 ≤ ε*b) {i : ℕ} (dip : Dip f i (b*h) ε) :
    ∃ j < b, rate f (i+j*h) h + ε/2 ≤ rate f i (b*h) := by
  obtain ⟨u,inside,loss⟩ := dip
  let q := u/h
  have qu : q*h ≤ u := Nat.div_mul_le_self _ _
  have qb : q ≤ b := Nat.le_of_mul_le_mul_right (qu.trans inside) hh
  have short : (u:ℝ) - q*h ≤ h := by
    have eq : u%h+q*h = u := Nat.mod_add_div' u h
    have lt := Nat.mod_lt u hh
    exact sub_le_iff_le_add.mpr (by exact_mod_cast (show u ≤ h+q*h by omega))
  let v := min 1 (rate f i (b*h))
  by_contra missing
  have partialSum : (q:ℝ)*(v-ε/2) ≤ ∑ j ∈ range q, rate f (i+j*h) h := by
    have term (j : ℕ) (mem : j ∈ range q) : v-ε/2 ≤ rate f (i+j*h) h := by
      have gt := lt_of_not_ge (fun le => missing ⟨j,(mem_range.mp mem).trans_le qb,le⟩)
      exact sub_le_iff_le_add.mpr ((min_le_right _ _).trans gt.le)
    simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum term
  have low := mul_le_mul_of_nonneg_right partialSum (Nat.cast_nonneg h)
  rw [increments f i q hh] at low
  have inc := mono (Nat.add_le_add_left qu i)
  have minRate : min ((b*h:ℕ):ℝ) (f (i+b*h)-f i) = v*((b*h:ℕ):ℝ) := by
    dsimp only [v]
    rw [min_mul_of_nonneg _ _ (show 0 ≤ ((b*h:ℕ):ℝ) by positivity), one_mul, rate,
      div_mul_cancel₀ _ (by positivity)]
  rw [minRate, Nat.cast_mul] at loss
  have bound := mul_le_mul_of_nonneg_left (min_le_left 1 (rate f i (b*h)))
    (show 0 ≤ (b:ℝ)*h-q*h from sub_nonneg.mpr
      (mul_le_mul_of_nonneg_right (by exact_mod_cast qb) (by positivity)))
  have spend := mul_le_mul_of_nonneg_right (show (q:ℝ) ≤ b by exact_mod_cast qb)
    (show 0 ≤ ε*h by positivity)
  have spare := mul_le_mul_of_nonneg_right fine (Nat.cast_nonneg h)
  change ((b:ℝ)*h-q*h)*v ≤ _ at bound
  linarith only [bound, low, inc, loss, spend, spare, short,
    (show 0 < (h:ℝ) by positivity)]

private noncomputable def spread (f : ℕ → ℝ) (i b h : ℕ) :=
  ∑ j ∈ range b, (rate f (i+j*h) h - rate f i (b*h))^2

private theorem split (f : ℕ → ℝ) (i : ℕ) (hb : 0 < b) (hh : 0 < h) :
    spread f i b h + b * rate f i (b*h)^2 = ∑ j ∈ range b, rate f (i+j*h) h ^ 2 := by
  have mean : ∑ j ∈ range b, rate f (i+j*h) h = b * rate f i (b*h) := by
    refine mul_right_cancel₀ (show (h:ℝ) ≠ 0 by positivity) ?_
    rw [increments f i b hh, rate, Nat.cast_mul]
    rw [mul_assoc, mul_left_comm, div_mul_cancel₀ _ (by positivity)]
  simp only [spread, sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_range,
    nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, mean]
  ring

private theorem charge (mono : Monotone f) (hb : 0 < b) (hh : 0 < h)
    (pos : 0 < ε) (fine : 4 ≤ ε*b) (i : ℕ) [Decidable (Dip f i (b*h) ε)] :
    (if Dip f i (b*h) ε then (ε/2)^2 else 0) ≤ spread f i b h := by
  split
  · next dip =>
    obtain ⟨j,hj,low⟩ := fall mono hb hh pos fine dip
    have large : (ε/2)^2 ≤ (rate f (i+j*h) h - rate f i (b*h))^2 := by
      rw [sub_sq_comm]
      exact pow_le_pow_left₀ (by positivity) (le_sub_iff_add_le'.mpr low) _
    exact large.trans (single_le_sum (f := fun t =>
      (rate f (i+t*h) h - rate f i (b*h))^2) (fun _ _ => sq_nonneg _) (mem_range.mpr hj))
  exact sum_nonneg (fun _ _ => sq_nonneg _)

open scoped Classical in
/-- Number of translated length-k intervals showing a dip. -/
noncomputable def dips (f : ℕ → ℝ) (n k : ℕ) (ε : ℝ) :=
  #{i ∈ range (n+1-k) | Dip f i k ε}

private theorem step (mono : Monotone f) (hb : 0 < b) (hh : 0 < h)
    (pos : 0 < ε) (fine : 4 ≤ ε*b) (n : ℕ) :
    (dips f n (b*h) ε : ℝ) * (ε/2)^2 + b * energy f n (b*h) ≤ b * energy f n h := by
  classical
  let s := range (n+1-b*h)
  have sum : ∑ i ∈ s, ((if Dip f i (b*h) ε then (ε/2)^2 else 0) +
      (b:ℝ) * rate f i (b*h)^2) ≤ ∑ i ∈ s, ∑ j ∈ range b, rate f (i+j*h) h ^ 2 := by
    refine sum_le_sum fun i _ => ?_
    rw [← split f i hb hh]
    exact add_le_add_left (charge mono hb hh pos fine i) _
  have shifted (j : ℕ) (hj : j ∈ range b) :
      ∑ i ∈ s, rate f (i+j*h) h ^ 2 ≤ energy f n h := by
    have subset : s.image (fun i => i+j*h) ⊆ range (n+1-h) := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      have right := Nat.mul_le_mul_right h (show j+1 ≤ b from mem_range.mp hj)
      rw [Nat.succ_mul] at right
      exact mem_range.mpr (by have := mem_range.mp hi; omega)
    rw [← sum_image (f := fun x => rate f x h ^ 2) (fun _ _ _ _ e => Nat.add_right_cancel e)]
    exact sum_le_sum_of_subset_of_nonneg subset fun _ _ _ => sq_nonneg _
  rw [sum_comm (s := s) (t := range b), sum_add_distrib, ← sum_filter,
    sum_const, nsmul_eq_mul, ← Finset.mul_sum] at sum
  refine sum.trans ((sum_le_sum shifted).trans (le_of_eq ?_))
  rw [sum_const, card_range, nsmul_eq_mul]

/-- Across all powers of b, dips are paid for by the sum of squares
of the unit increments, with no dependence on the number of scales. -/
theorem budget (mono : Monotone f) (hb : 0 < b) (pos : 0 < ε) (fine : 4 ≤ ε*b)
    (n s : ℕ) :
    (∑ j ∈ range s, (dips f n (b^(j+1)) ε : ℝ)) * (ε/2)^2 ≤
      b * ∑ i ∈ range n, (f (i+1)-f i)^2 := by
  have each (j : ℕ) (_ : j ∈ range s) :
      (dips f n (b^(j+1)) ε : ℝ) * (ε/2)^2 ≤
        b * energy f n (b^j) - b * energy f n (b^(j+1)) := by
    rw [pow_succ']
    exact le_sub_iff_add_le.mpr (step mono hb (pow_pos hb _) pos fine n)
  have total := sum_le_sum each
  rw [← Finset.sum_mul, sum_range_sub' (fun j => (b:ℝ) * energy f n (b^j)), pow_zero] at total
  have tail : 0 ≤ (b:ℝ) * energy f n (b^s) :=
    mul_nonneg (by positivity) (sum_nonneg (fun _ _ => sq_nonneg _))
  simpa only [energy, Nat.add_sub_cancel, rate, Nat.cast_one, div_one] using
    total.trans (sub_le_self _ tail)

end MatrixMortality.ProfileDip
