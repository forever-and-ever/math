import MatrixMortality.SignedCover
import MatrixMortality.PowerRatios

/-!
# Landing a signed diagram

Choose the counts near the unique positive ratio where the two
endpoint terms cancel. Approach from the side giving a positive
remainder. The cone needs no lower bound on its relative size.
-/

namespace MatrixMortality.TwinCuts

/-- A positive interval where the two endpoint terms almost cancel. -/
theorem opening {r s : ℚ} (sign : 0 < r*s) :
    ∃ l h : ℚ, 0 < l ∧ l < h ∧ ∀ t : ℚ, l < t → t < h →
      0 < s-t*r ∧ 4*(s-t*r) ≤ 3*t ∧ 40*(s-t*r) ≤ 9 := by
  have centre : 0 < s/r := div_pos_iff.mpr (by
    rw [mul_comm] at sign
    exact mul_pos_iff.mp sign)
  let ε := min (s/r/4) (1/5)
  have ep : 0 < ε := lt_min (by positivity) (by norm_num)
  have room : ∀ t : ℚ, s/r/2 < t → 0 < s-t*r → s-t*r < ε →
      0 < s-t*r ∧ 4*(s-t*r) ≤ 3*t ∧ 40*(s-t*r) ≤ 9 := by
    intro t ht low small
    have w : ε ≤ s/r/4 := min_le_left _ _
    have h : ε ≤ 1/5 := min_le_right _ _
    exact ⟨low, by linarith only [centre, ht, small, w], by linarith only [small, h]⟩
  rcases mul_pos_iff.mp sign with pos | neg
  · refine ⟨max (s/r/2) ((s-ε)/r), s/r, lt_max_of_lt_left (by positivity),
      max_lt (by linarith only [centre]) (div_lt_div_of_pos_right (by linarith) pos.1), ?_⟩
    intro t lo hi
    obtain ⟨half, lower⟩ := max_lt_iff.mp lo
    exact room t half (sub_pos.mpr ((lt_div_iff₀ pos.1).mp hi))
      (by linarith only [(div_lt_iff₀ pos.1).mp lower])
  · have gap : s/r < (s-ε)/r := (lt_div_iff_of_neg neg.1).mpr (by
      rw [div_mul_cancel₀ _ neg.1.ne]
      linarith only [ep])
    refine ⟨s/r, (s-ε)/r, centre, gap, ?_⟩
    intro t lo hi
    exact room t (by linarith only [centre, lo]) (sub_pos.mpr ((div_lt_iff_of_neg neg.1).mp lo))
      (by linarith only [(lt_div_iff_of_neg neg.1).mp hi])

/-- Arithmetic compatibility along two progressions. The denominator away
from six must cancel; the low bit and trit put the result in the cone. -/
def Ready (x y : ℚ) (m a b : ℕ) : Prop :=
  ∀ i j : ℕ, 0 < i → 0 < j → i ≡ a [MOD m] → j ≡ b [MOD m] →
    ∃ M : ℤ, M ≡ 1 [ZMOD 3] ∧ M ≡ 1 [ZMOD -2] ∧
      (M:ℚ) = (-2)^(i+1)*x + 3^j*(2*y+1)

variable {x y : ℚ} {i j m a b : ℕ} {M : ℤ}

private theorem fit (cover : Cover) (pos : 0 < M) (trit : M ≡ 1 [ZMOD 3])
    (bit : M ≡ 1 [ZMOD -2]) (w : 4*M ≤ 3*2^i) (h : 40*M ≤ 9*3^j) :
    Ink (i+1) (j+1) M := by
  by_cases even : Even i
  · exact (cover.ink (show Cone i j M from ⟨pos, even, trit, bit, w, h⟩)).relax
      (Nat.le_succ i) (Nat.le_succ j)
  have even' : Even (i+1) := by rw [Nat.even_add]; simp [even]
  have w' : 4*M ≤ 3*2^(i+1) := by rw [pow_succ]; linarith only [w, pos]
  exact (cover.ink (show Cone (i+1) j M from ⟨pos, even', trit, bit, w', h⟩)).relax
    le_rfl (Nat.le_succ j)

private theorem land (cover : Cover) (trit : M ≡ 1 [ZMOD 3]) (bit : M ≡ 1 [ZMOD -2])
    (eq : (M:ℚ) = (-2)^(i+1)*x + 3^j*(2*y+1))
    (slope : (-1:ℚ)^i = (-1)^a)
    (gap : 0 < 2*y+1-2^i/3^j*(2*(-1)^a*x) ∧
      4*(2*y+1-2^i/3^j*(2*(-1)^a*x)) ≤ 3*2^i/3^j ∧
      40*(2*y+1-2^i/3^j*(2*(-1)^a*x)) ≤ 9) :
    ∃ u : ℤ, Strip (-2) 3 i j u ∧ (-2)^i*x = 3^j*y+u := by
  have value : (M:ℚ) = (2*y+1-2^i/3^j*(2*(-1)^a*x))*3^j := by
    rw [eq, pow_succ, neg_pow (2:ℚ) i, slope]
    field_simp
    ring
  have pos : 0 < M := by
    have low : 0 < (M:ℚ) := value.symm ▸ mul_pos gap.1 (by positivity)
    exact_mod_cast low
  have width : 4*M ≤ 3*2^i := by
    have w := (le_div_iff₀ (by positivity : (0:ℚ) < 3^j)).mp gap.2.1
    rw [mul_assoc, ← value] at w
    exact_mod_cast w
  have height : 40*M ≤ 9*3^j := by
    have h := mul_le_mul_of_nonneg_right gap.2.2 (by positivity : (0:ℚ) ≤ 3^j)
    rw [mul_assoc, ← value] at h
    exact_mod_cast h
  obtain ⟨u, path, mass⟩ := (fit cover pos trit bit width height).spell le_rfl le_rfl
  have balance : (M:ℚ) = 3^j-2*u := by exact_mod_cast mass
  rw [pow_succ] at eq
  exact ⟨u, path, by linarith only [balance, eq]⟩

/-- Compatible progressions on the cancelling side give exact hits
with both counts arbitrarily large. The only remaining input is the cover. -/
theorem Cover.align (cover : Cover) (ready : Ready x y m a b) (step : 0 < m)
    (sign : 0 < (2*(-1)^a*x)*(2*y+1)) (start : ℕ) :
    ∃ i j, i ≡ a [MOD m] ∧ j ≡ b [MOD m] ∧ start ≤ i ∧ start ≤ j ∧
      ∃ u : ℤ, Strip (-2) 3 i j u ∧ (-2)^i*x = 3^j*y+u := by
  obtain ⟨l, h, pos, gap, small⟩ := opening sign
  obtain ⟨i, j, hi, hj, lower, upper⟩ :=
    Ferrers.rationalPowerRatios a b (start+1) (by positivity : 0 < m*2) pos gap
  have il := hi.trans (Nat.le_mul_of_pos_left i (by positivity : 0 < m*2))
  have jl := hj.trans (Nat.le_mul_of_pos_left j (by positivity : 0 < m*2))
  have left : m*2*i+a ≡ a [MOD m] := by rw [mul_assoc]; exact Nat.ModEq.modulus_mul_add
  have right : m*2*j+b ≡ b [MOD m] := by rw [mul_assoc]; exact Nat.ModEq.modulus_mul_add
  obtain ⟨M, trit, bit, eq⟩ := ready _ _ (by omega) (by omega) left right
  have phase : (-1:ℚ)^(m*2*i+a) = (-1)^a := by
    have even : Even (m*2*i) := Even.mul_right (Even.mul_left (by decide : Even 2) m) i
    rw [pow_add, even.neg_one_pow, one_mul]
  have inside := small _ lower upper
  rw [← mul_div_assoc] at inside
  exact ⟨_, _, left, right, by omega, by omega, land cover trit bit eq phase inside⟩

private theorem prepared {x : ℤ} (trit : x ≡ 1 [ZMOD 3]) (y : ℤ) :
    Ready x y m a b := by
  intro i j _ jp _ _
  refine ⟨(-2)^(i+1)*x + 3^j*(2*y+1), ?_, ?_, by push_cast; rfl⟩
  · have low : (-2:ℤ)^(i+1)*x ≡ 1 [ZMOD 3] := by
      simpa using ((show (-2:ℤ) ≡ 1 [ZMOD 3] by decide).pow (i+1)).mul trit
    have high : (3:ℤ)^j*(2*y+1) ≡ 0 [ZMOD 3] := Int.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left (dvd_pow_self 3 jp.ne') _)
    simpa using low.add high
  · have low : (-2:ℤ)^(i+1)*x ≡ 0 [ZMOD -2] := Int.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left (dvd_pow_self (-2) (Nat.succ_ne_zero _)) _)
    have high : (2*y+1) ≡ 1 [ZMOD -2] := Int.modEq_iff_dvd.mpr ⟨y, by ring⟩
    simpa using low.add (((show (3:ℤ) ≡ 1 [ZMOD -2] by decide).pow j).mul high)

/-- Under tripling plus one and legal negative halving, every integer
reaches every integer congruent to one modulo three. -/
theorem Cover.integers (cover : Cover) {x : ℤ} (trit : x ≡ 1 [ZMOD 3]) (y : ℤ)
    (start : ℕ) : ∃ n, start ≤ n ∧ NegativeHalf.Walk y n x := by
  have nz : (2*x)*(2*y+1) ≠ 0 := by
    have digit := trit.eq
    exact mul_ne_zero (by omega) (by omega)
  obtain ⟨a, sign⟩ : ∃ a : ℕ, 0 < (2*(-1)^a*(x:ℚ))*(2*(y:ℚ)+1) := by
    rcases lt_or_gt_of_ne nz with neg | pos
    · refine ⟨1, ?_⟩
      have bound : (2*(x:ℚ))*(2*y+1) < 0 := by exact_mod_cast neg
      linarith only [bound]
    · refine ⟨0, ?_⟩
      simpa using (show 0 < (2*(x:ℚ))*(2*y+1) by exact_mod_cast pos)
  obtain ⟨i, j, _, _, high, _, u, word, hit⟩ := cover.align (prepared trit y)
    (by decide : 0 < 1) (a := a) (b := 0) sign start
  have eq : (-2)^i*x = 3^j*y+u := by exact_mod_cast hit
  exact ⟨0+(i+j), by omega, word.reverse eq .start⟩

end MatrixMortality.TwinCuts
