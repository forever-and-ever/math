import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# The central interval for consecutive digits in a rational base

After m steps the map is x ↦ (aᵐx−i)/bᵐ. One residue modulo a
chooses the last digit. The opposite end, modulo powers of b,
explains why covering residues modulo a alone does not suffice.
-/

namespace MatrixMortality.RationalStrip

/-- Read one further letter on the left of the current product. -/
inductive Write (a b D : ℤ) : ℕ → ℤ → Prop
  | empty : Write a b D 0 0
  | put {m i d} : Write a b D m i → 0 ≤ d → d ≤ D → Write a b D (m+1) (a*i + b^m*d)

/-- Numerator with every digit equal to one. -/
def span (a b : ℤ) : ℕ → ℤ
  | 0 => 0
  | m+1 => a * span a b m + b^m

/-- First point of the central strip. -/
def edge (a b : ℤ) (m : ℕ) : ℤ := (b-1) * span a b m - b^m + 1

variable {a b D i : ℤ} {m : ℕ}

private theorem peel {l h z : ℤ} (ap : 0 < a) (zp : 0 < z) (unit : IsCoprime a z)
    (digits : a ≤ D+1) (room : z ≤ h-l+1)
    (lo : a*l + (z-1)*(a-1) ≤ i) (hi : i ≤ a*h + z*D - (z-1)*(a-1)) :
    ∃ j d : ℤ, l ≤ j ∧ j ≤ h ∧ 0 ≤ d ∧ d ≤ D ∧ a*j + z*d = i := by
  obtain ⟨x,y,id⟩ := unit
  let j := l + (x*i-l)%z
  let d := y*i + a*((x*i-l)/z)
  have left : l ≤ j := le_add_of_nonneg_right (Int.emod_nonneg _ zp.ne')
  have width : j < l+z := add_lt_add_right (Int.emod_lt_of_pos _ zp) _
  have eq : a*j + z*d = i := by
    unfold j d
    linear_combination i * id + a * Int.emod_add_mul_ediv (x*i-l) z
  have cheap : 0 ≤ d := by
    by_contra! neg
    have high := mul_le_mul_of_nonneg_left (show j ≤ l+z-1 by omega) ap.le
    have low := mul_le_mul_of_nonneg_left (show d ≤ -1 by omega) zp.le
    linarith only [eq, high, low, lo]
  by_cases small : d ≤ D
  · exact ⟨j,d,left,by omega,cheap,small,eq⟩
  let k := (D-d)/a
  have rem := Int.emod_nonneg (D-d) ap.ne'
  have bound := Int.emod_lt_of_pos (D-d) ap
  have cut : (D-d)%a + a*k = D-d := Int.emod_add_mul_ediv _ _
  have neg : k ≤ 0 := by
    by_contra! pos
    have high := mul_pos ap pos
    omega
  have near : D-a+1 ≤ d+a*k := by omega
  have exactCut : a*(j-z*k) + z*(d+a*k) = i := by linear_combination eq
  have right : j-z*k ≤ h := by
    by_contra! far
    have big := mul_le_mul_of_nonneg_left (show h+1 ≤ j-z*k by omega) ap.le
    have last := mul_le_mul_of_nonneg_left near zp.le
    linarith only [exactCut, big, hi, last]
  have shift := mul_nonpos_of_nonneg_of_nonpos zp.le neg
  exact ⟨j-z*k, d+a*k, by omega, right, by omega, by omega, exactCut⟩

private theorem positive (ap : 0 < a) (bp : 0 < b) (m : ℕ) : 0 ≤ span a b m := by
  induction m with
  | zero => exact le_rfl
  | succ n prev => rw [span]; positivity

private theorem advance (a b : ℤ) (m : ℕ) :
    edge a b (m+1) = a*edge a b m + (b^m-1)*(a-1) := by
  simp only [edge, span, pow_succ]
  ring

/-- Every integer in the strip is attained, even at finite length. -/
theorem cover (ap : 0 < a) (bp : 0 < b) (unit : IsCoprime a b)
    (digits : a ≤ D+1) (overlap : 2*b ≤ D+1)
    (lo : edge a b m ≤ i) (hi : i ≤ D * span a b m - edge a b m) :
    Write a b D m i := by
  induction m generalizing i with
  | zero =>
    have nonneg : 0 ≤ i := by simpa [span, edge] using lo
    have nonpos : i ≤ 0 := by simpa [span, edge] using hi
    exact (le_antisymm nonneg nonpos) ▸ Write.empty
  | succ m ih =>
    have atLeast : 1 ≤ b^m := one_le_pow₀ (by omega)
    have width : b^m ≤ D * span a b m - edge a b m - edge a b m + 1 := by
      have gain := mul_nonneg (show 0 ≤ D-2*(b-1) by omega) (positive ap bp m)
      unfold edge
      linarith only [gain, atLeast]
    have l : a*edge a b m + (b^m-1)*(a-1) ≤ i := by
      simpa only [advance] using lo
    have h : i ≤ a*(D*span a b m - edge a b m) + b^m*D - (b^m-1)*(a-1) := by
      rw [show a*(D*span a b m - edge a b m) + b^m*D - (b^m-1)*(a-1) =
          D*span a b (m+1) - edge a b (m+1) by rw [span, advance]; ring]
      exact hi
    obtain ⟨j,d,left,right,cheap,small,rfl⟩ := peel ap (by positivity : 0 < b^m)
      unit.pow_right digits width l h
    exact (ih left right).put cheap small

/-- The residue of the constant digit b−1 forces a minimum, regardless
of the upper digit bound. In particular the integer just below the strip
cannot occur. -/
theorem barrier (ap : 0 < a) (bp : 0 < b) (unit : IsCoprime a b)
    (w : Write a b D m i) {t : ℤ} (address : i = (b-1)*span a b m + b^m*t) :
    0 ≤ t := by
  induction w generalizing t with
  | empty => simpa [span] using (congrArg (fun z : ℤ => 0 ≤ z) address).mp le_rfl
  | @put m i d _ low _ ih =>
    have eq : a*i + b^m*d = (b-1)*(a * span a b m + b^m) + b^m*b*t :=
      by simpa only [span, pow_succ] using address
    have div : b^m ∣ a*(i-(b-1)*span a b m) := by
      refine ⟨b-1+b*t-d, ?_⟩
      linear_combination eq
    obtain ⟨k, hk⟩ := (unit.symm.pow_left).dvd_of_dvd_mul_left div
    have carry := ih (sub_eq_iff_eq_add'.mp hk)
    have next : b*t = a*k+d-(b-1) := by
      refine mul_left_cancel₀ (pow_ne_zero m bp.ne') ?_
      linear_combination a * hk - eq
    by_contra! neg
    have out := mul_le_mul_of_nonneg_left (show t ≤ -1 by omega) bp.le
    linarith only [out, next, low, mul_nonneg ap.le carry]

end MatrixMortality.RationalStrip
