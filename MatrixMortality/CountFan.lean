import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A bounded band along an irrational slope

On a semilinear count set with bounded log multiplier, a fixed
lower bound for that multiplier bounds length too, provided no
nonzero count vector has multiplier one.
-/

namespace MatrixMortality.CountFan

open Set Pointwise AddSubmonoid

variable {M : Type} [AddCommMonoid M] (f g : M →+ ℝ) {S : Set M} {lo hi : ℝ}

private theorem linear (indep : ∀ x, f x = 0 → x = 0) (lin : IsLinearSet S)
    (ceiling : ∀ x ∈ S, f x ≤ hi) :
    ∃ C : ℝ, ∀ x ∈ S, lo ≤ f x → g x ≤ C := by
  obtain ⟨a, t, ht, rfl⟩ := lin
  have negative (x : M) (hx : x ∈ t) : f x ≤ 0 := by
    by_contra! hp
    obtain ⟨n, surplus⟩ := exists_nat_gt ((hi-f a)/f x)
    have room := (div_lt_iff₀ hp).mp surplus
    have hit : a+n • x ∈ a +ᵥ (closure t : Set M) :=
      mem_vadd_set.mpr ⟨n • x, nsmul_mem (subset_closure hx) n, rfl⟩
    have upper : f a + n * f x ≤ hi := by
      simpa only [map_add, map_nsmul, nsmul_eq_mul] using ceiling _ hit
    linarith only [upper, room]
  obtain ⟨B, hB⟩ := (ht.image (fun x => g x / (-f x))).bddAbove
  let R := max B 0
  have paid (x : M) (hx : x ∈ closure t) : g x ≤ R * (-f x) := by
    induction hx using closure_induction with
    | mem x hx =>
      rcases (negative x hx).eq_or_lt with h | h
      · simp [indep x h]
      · have ratio : g x / (-f x) ≤ B :=
          hB (mem_image_of_mem _ hx)
        exact (div_le_iff₀ (neg_pos.mpr h)).mp (ratio.trans (le_max_left _ _))
    | zero => simp
    | add x y _ _ left right =>
      rw [map_add, map_add, neg_add, mul_add]
      exact add_le_add left right
  refine ⟨g a + R*(f a-lo), ?_⟩
  intro x hx floor
  obtain ⟨y, hy, rfl⟩ := mem_vadd_set.mp hx
  have lower : lo ≤ f a + f y := (map_add f a y) ▸ floor
  have debt : -f y ≤ f a-lo := by linarith only [lower]
  exact (map_add g a y).le.trans
    (add_le_add le_rfl ((paid y hy).trans (mul_le_mul_of_nonneg_left debt (le_max_right _ _))))

/-- An arbitrary additive statistic stays bounded on each fixed strip. -/
theorem strip (indep : ∀ x, f x = 0 → x = 0) (sem : IsSemilinearSet S)
    (ceiling : ∀ x ∈ S, f x ≤ hi) :
    ∃ C : ℝ, ∀ x ∈ S, lo ≤ f x → g x ≤ C := by
  obtain ⟨T, finite, lin, rfl⟩ := sem
  induction T, finite using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert s t _ _ ih =>
    have sub : ∀ x ∈ s, f x ≤ hi :=
      fun x hx => ceiling x (mem_sUnion_of_mem hx (mem_insert _ _))
    obtain ⟨A, left⟩ := linear (lo := lo) f g indep (lin s (mem_insert _ _)) sub
    obtain ⟨B, right⟩ := ih (fun u hu => lin u (mem_insert_of_mem _ hu))
      (fun x hx => ceiling x (sUnion_mono (subset_insert s t) hx))
    refine ⟨max A B, ?_⟩
    intro x hx lower
    rcases (show x ∈ s ∪ ⋃₀ t by simpa only [sUnion_insert] using hx) with l | r
    · exact (left x l lower).trans (le_max_left _ _)
    · exact (right x r lower).trans (le_max_right _ _)

/-- In coordinates (excess, real deficit), subtract a hit close to
the edge and a bounded correction for the lattice class. The
remainder is long and within bounded error of the chosen ray. -/
theorem splice {k D h B K H c d N : ℝ} (hp : 0 < h)
    (large : (N+2*B)*h ≤ D)
    (place : |K-(k-D/h)| ≤ B) (edge : |H| ≤ B)
    (offset : |c| ≤ B) (cost : |d| ≤ B) :
    N ≤ k-K-c ∧ |D-H-d-h*(k-K-c)| ≤ 2*B*(1+h) := by
  have left := (abs_le.mp place).1
  have right := (abs_le.mp place).2
  have paid : N+2*B ≤ D/h := (le_div_iff₀ hp).mpr large
  refine ⟨by linarith only [paid, right, (abs_le.mp offset).2], ?_⟩
  have bound : |h*((K-(k-D/h))+c)| ≤ h*(2*B) := by
    rw [abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith only [left, (abs_le.mp offset).1],
        by linarith only [right, (abs_le.mp offset).2]⟩) hp.le
  have identity : h*((K-(k-D/h))+c) = D-h*(k-K-c) := by
    rw [mul_add, mul_sub, mul_sub, mul_div_cancel₀ _ hp.ne']
    ring
  have control : |D-h*(k-K-c)| ≤ h*(2*B) := by simpa only [identity] using bound
  exact abs_le.mpr
    ⟨by linarith only [(abs_le.mp control).1, (abs_le.mp edge).2, (abs_le.mp cost).2],
     by linarith only [(abs_le.mp control).2, (abs_le.mp edge).1, (abs_le.mp cost).1]⟩

/-- The two coordinates of a lattice combination are nonnegative
once its deficit is between the two loop rays. -/
theorem cone {u v a b x y : ℝ} (width : a < b) (first : 0 < u) (second : 0 < v)
    (low : a * (x*u+y*v) ≤ x*(a*u)+y*(b*v))
    (high : x*(a*u)+y*(b*v) ≤ b * (x*u+y*v)) : 0 ≤ x ∧ 0 ≤ y := by
  have dx : 0 ≤ x*((b-a)*u) := by linarith only [high]
  have dy : 0 ≤ y*((b-a)*v) := by linarith only [low]
  exact ⟨nonneg_of_mul_nonneg_left dx (mul_pos (sub_pos.mpr width) first),
    nonneg_of_mul_nonneg_left dy (mul_pos (sub_pos.mpr width) second)⟩

end MatrixMortality.CountFan
