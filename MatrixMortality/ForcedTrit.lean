import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Only one cut at each trit

Record the count difference at each translated step. Before a last
crossing, the last recorded height is nonpositive. A real bound
prevents negative heights and bounds the binary number formed by
the positions of the zeros. Its residue modulo three determines
the entire list.
-/

namespace MatrixMortality.ForcedTrit

/-- Real contribution of the translated letters, outermost first. -/
def offset (a : ℚ) : List ℤ → ℚ
  | [] => 0
  | h :: hs => a^h + 2 * offset a hs

/-- Each zero contributes its binary place value. -/
def mask : List ℤ → ℕ
  | [] => 0
  | h :: hs => (if h = 0 then 1 else 0) + 2 * mask hs

/-- The list either has no translated letter or ends in the last
low translation. Heights can drop by at most one. -/
def Cut : List ℤ → Prop
  | [] => True
  | [h] => h ≤ 0
  | h :: i :: hs => h ≤ i+1 ∧ Cut (i :: hs)

variable {a x : ℚ} {i : ℕ} {s : List ℤ}

private theorem cost (live : 0 < a) (s : List ℤ) :
    (mask s : ℚ) ≤ offset a s := by
  induction s with
  | nil => exact le_rfl
  | cons h t ih =>
    have digit : ((if h = 0 then 1 else 0 : ℕ) : ℚ) ≤ a^h := by
      by_cases zero : h = 0
      · simp [zero]
      · simp only [if_neg zero, Nat.cast_zero]
        exact (zpow_pos live h).le
    rw [mask, offset, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    exact add_le_add digit (mul_le_mul_of_nonneg_left ih (by norm_num))

private theorem low (live : 0 < a) (small : a ≤ 3/22)
    (bill : offset a s < 5) : ∀ h ∈ s, 0 ≤ h := by
  induction s with
  | nil => simp
  | cons h t ih =>
    have term : a^h + 2 * offset a t < 5 := bill
    have pos := zpow_pos live h
    have rest : offset a t < 5 := by linarith only [term, pos]
    have top : 0 ≤ h := by
      by_contra! neg
      have high : (5:ℚ) < a ^ (-1:ℤ) := by
        rw [zpow_neg_one]
        exact (lt_inv_comm₀ (by norm_num) live).mpr (by linarith only [small])
      have first := zpow_right_anti₀ live (show a ≤ 1 by linarith only [small])
        (show h ≤ -1 by omega)
      have nonneg := (Nat.cast_nonneg (α := ℚ) (mask t)).trans (cost live t)
      linarith only [term, high, first, nonneg]
    exact List.forall_mem_cons.mpr ⟨top, ih rest⟩

private theorem last_bit {h : ℤ} (cut : Cut (h::s)) (floor : ∀ i ∈ h::s, 0 ≤ i) :
    0 < mask (h::s) := by
  induction s generalizing h with
  | nil =>
    have zero : h = 0 := le_antisymm cut (floor h (by simp))
    simp [mask, zero]
  | cons j t ih =>
    have active := ih (show Cut (j::t) from cut.2) (List.forall_mem_cons.mp floor).2
    rw [mask]
    omega

/-- The upper fixed point and the three branch ceilings. -/
theorem thresholds (live : 0 < a) (small : a ≤ 3/22)
    {c : ℚ} (fixed : c = (2+a)/(1-4*a)) :
    c ≤ 47/10 ∧ a*c < 3 ∧ 1+2*a*c < 4 ∧ 2+a+4*a*c < 5 := by
  have den : 0 < 1-4*a := by linarith only [small]
  have cap : c ≤ 47/10 := by
    rw [fixed, div_le_iff₀ den]
    linarith only [small]
  have prod := mul_le_mul_of_nonneg_left cap live.le
  exact ⟨cap, by linarith only [prod, small], by linarith only [prod, small],
    by linarith only [prod, small]⟩

/-- Below the next representative of the trit the entire cut is forced. -/
theorem parse (live : 0 < a) (small : a ≤ 3/22)
    (cut : Cut s) (residue : mask s % 3 = i)
    (real : offset a s ≤ x) (limit : x < (i : ℚ)+3) :
    (i = 0 ∧ s = []) ∨ (i = 1 ∧ s = [0]) ∨ (i = 2 ∧ s = [1,0]) := by
  have bound : i < 3 := residue ▸ Nat.mod_lt _ (by decide)
  have digits : (mask s : ℚ) < (i : ℚ)+3 := (cost live s).trans_lt (real.trans_lt limit)
  have room : mask s < i+3 := by exact_mod_cast digits
  have same : mask s = i := by omega
  have few : mask s ≤ 2 := by omega
  have cheap : offset a s < 5 := by
    have atMost : (i : ℚ) ≤ 2 := by exact_mod_cast (show i ≤ 2 by omega)
    linarith only [atMost, limit, real]
  have floor := low live small cheap
  cases s with
  | nil => exact .inl ⟨same.symm,rfl⟩
  | cons h t =>
    obtain ⟨hh,rest⟩ := List.forall_mem_cons.mp floor
    cases t with
    | nil =>
      have zero : h = 0 := le_antisymm cut hh
      exact .inr (.inl ⟨by simpa [zero, mask] using same.symm, by rw [zero]⟩)
    | cons j u =>
      have link : h ≤ j+1 ∧ Cut (j::u) := cut
      cases u with
      | nil =>
        have zero : j = 0 := le_antisymm link.2 (rest j (by simp))
        have one : h = 1 := by
          have distinct : h ≠ 0 := by
            intro eq
            have pair : mask [h,j] = 3 := by simp [mask, eq, zero]
            omega
          omega
        exact .inr (.inr ⟨by simpa [zero, one, mask] using same.symm, by rw [one,zero]⟩)
      | cons l u =>
        have active := last_bit (h := l) (s := u) link.2.2 (List.forall_mem_cons.mp rest).2
        have wide : 4 ≤ mask (h::j::l::u) := by
          rw [mask, mask]
          omega
        omega

end MatrixMortality.ForcedTrit
