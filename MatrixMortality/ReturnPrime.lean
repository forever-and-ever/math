import MatrixMortality.ReturnFault
import MatrixMortality.PadicValuation

/-!
# Choosing the two scales independently

The real scale is set first. Increasing the prime afterwards makes an
arbitrary finite range of integer coefficient comparisons exact, without
shrinking the real scale to zero.
-/

namespace MatrixMortality.ReturnHinge

/-- No nonzero integer below the comparison bound vanishes at the place. -/
def Clear {q : ℚ} (s : Place q) (p : ℕ) :=
  ∀ a : ℤ, a ≠ 0 → a.natAbs < p → (a : ℚ)⁻¹ ∈ s.ring

theorem Clear.erase {q : ℚ} {s : Place q} {p : ℕ} {a : ℤ} (h : Clear s p)
    (lim : a.natAbs < p) (e : Reads s 1 a 0) : a = 0 := by
  by_contra ne
  have nz : (a : ℚ) ≠ 0 := by exact_mod_cast ne
  have unit := (e.symm.mul (Reads.exact_of (h a ne lim))).alter (mul_inv_cancel₀ nz)
  exact unit.unit.1 (zero_mul _)

/-- Ratio used by both local tests. -/
def radix (N M : ℕ) : ℚ := -(M : ℚ)/(N*(M : ℚ)+1)

theorem radix_bounds {N M : ℕ} (hn : 0 < N) (hm : 0 < M) :
    radix N M < 0 ∧ 1/((N:ℚ)+1) ≤ |radix N M| ∧ |radix N M| ≤ 1/(N:ℚ) := by
  have sign : radix N M < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity))
    (by positivity)
  refine ⟨sign,?_⟩
  rw [abs_of_neg sign,radix,neg_div,neg_neg]
  have one : 1 ≤ (M : ℚ) := by exact_mod_cast hm
  exact ⟨(div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith),
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)⟩

namespace Place

variable {p : ℕ} [Fact p.Prime]

/-- The localization at the prime p. -/
def integers (p : ℕ) [Fact p.Prime] : Subring ℚ where
  carrier := {x | 0 ≤ padicValRat p x}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by
    intro x h
    change 0 ≤ padicValRat p (-x)
    rw [padicValRat.neg]
    exact h
  add_mem' := by
    intro x y h k
    by_cases z : x+y=0
    · simp [z]
    · exact (le_min h k).trans (padicValRat.min_le_padicValRat_add z)
  mul_mem' := by
    intro x y h k
    by_cases z : x*y=0
    · simp [z]
    · change 0 ≤ padicValRat p (x*y)
      rw [padicValRat.mul (left_ne_zero_of_mul z) (right_ne_zero_of_mul z)]
      exact add_nonneg h k

private theorem closed {a : ℤ} (ne : a ≠ 0) (lim : a.natAbs < p) :
    (a:ℚ)⁻¹ ∈ integers p := by
  have nd : ¬ (p : ℤ) ∣ a := by
    intro bad
    have div : p ∣ a.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr bad
    exact lim.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr ne) div)
  change 0 ≤ padicValRat p (a:ℚ)⁻¹
  rw [padicValRat.inv,(PadicValuation.intCast_isUnit_of_not_dvd nd).2]
  simp

private theorem at_one {z : ℚ} (pos : 0 < padicValRat p z) :
    1+z ≠ 0 ∧ padicValRat p (1+z) = 0 := by
  have ne : 1+z ≠ 0 := by
    intro bad
    have h : z= -1 := eq_neg_of_add_eq_zero_right bad
    exact pos.ne' (by simp [h])
  have nz : z ≠ 0 := fun h => pos.ne' (by simp [h])
  exact ⟨ne,(padicValRat.add_eq_of_lt ne one_ne_zero nz (by simpa using pos)).trans
    padicValRat.one⟩

private theorem raised {q : ℚ} (pos : 0 < padicValRat p q) {e : ℚ} (he : e ∈ integers p) :
    1+q*e ≠ 0 ∧ (1+q*e)⁻¹ ∈ integers p := by
  by_cases z : q*e = 0
  · simp [z]
  · have small : 0 < padicValRat p (q*e) := by
      rw [padicValRat.mul (left_ne_zero_of_mul z) (right_ne_zero_of_mul z)]
      exact add_pos_of_pos_of_nonneg pos he
    refine ⟨(at_one small).1,?_⟩
    change 0 ≤ padicValRat p (1+q*e)⁻¹
    rw [padicValRat.inv,(at_one small).2]
    simp

/-- Realize the abstract coefficient tests at any sufficiently large prime. -/
def atPrime {q : ℚ} (large : 2 < p) (pos : 0 < padicValRat p q) : Place q where
  ring := integers p
  small := pos.le
  half := by simpa using closed (p := p) (a := 2) (by decide) large
  proper _ he := (raised pos he).1
  lift _ he := (raised pos he).2

theorem clear {q : ℚ} (large : 2 < p) (pos : 0 < padicValRat p q) :
    Clear (atPrime large pos) p := fun _ h k => closed h k

theorem small_radix {N M : ℕ} (hm : 0 < M) (div : p ∣ M) :
    0 < padicValRat p (radix N M) := by
  have val : 0 < padicValRat p (M : ℚ) := by
    rw [padicValRat.of_nat]
    exact_mod_cast one_le_padicValNat_of_dvd hm.ne' div
  have bot : padicValRat p ((N:ℚ)*M+1) = 0 := by
    cases N with
    | zero => simp
    | succ n =>
      have pos : 0 < padicValRat p ((n.succ:ℚ)*M) := by
        rw [padicValRat.mul (by positivity) (by positivity)]
        exact add_pos_of_nonneg_of_pos (zero_le_padicValRat_of_nat _) val
      rw [add_comm]
      exact (at_one pos).2
  rw [radix,padicValRat.div (by exact neg_ne_zero.mpr (by positivity)) (by positivity),
    padicValRat.neg,bot,sub_zero]
  exact val

end Place
end MatrixMortality.ReturnHinge
