import MatrixMortality.FourPeriod

/-!
# The exceptional binary alignment

If a single noncompact letter occurs once in each doubling, the
two gaps are powers of the same compact letter. The two powers
commute. After normalizing their common bottom right entry to one,
their matrices have the form 'before' and 'after' below.
-/

namespace MatrixMortality.DigitTrace

open scoped Matrix
open CongruenceBlindOrbit TorsionFold

local notation "Plate" => Square₂ ℚ

/-- Clearing a monic equation leaves a signed divisor of nine. -/
private theorem roots {r : ℚ} {m : ℤ} (eq : r^2 + 9 = m*r) :
    r = 1 ∨ r = 3 ∨ r = 9 ∨ r = -1 ∨ r = -3 ∨ r = -9 := by
  have clear : r.num^2 = (r.den : ℤ) * (m*r.num - 9*r.den) := by
    have cast : (r.num:ℚ)^2 = r.den * (m*(r.num:ℚ) - 9*r.den) := by
      rw [← Rat.mul_den_eq_num]
      linear_combination (r.den:ℚ)^2 * eq
    exact_mod_cast cast
  have dvd : r.den ∣ r.num.natAbs^2 := by
    have factor : (r.den : ℤ) ∣ r.num^2 := ⟨_, clear⟩
    simpa using Int.natAbs_dvd_natAbs.mpr factor
  have unit := (r.reduced.symm.pow_right (n := 2)).eq_one_of_dvd dvd
  have den : (r.num : ℚ) = r := by simpa [unit] using r.mul_den_eq_num.symm
  have divides : r.num ∣ 9 := by
    refine ⟨m - r.num, ?_⟩
    have cast : (9:ℚ) = r.num * ((m:ℚ) - r.num) := by
      rw [den]
      linear_combination eq
    exact_mod_cast cast
  have options (z : ℤ) (d : z ∣ 9) :
      z = 1 ∨ z = 3 ∨ z = 9 ∨ z = -1 ∨ z = -3 ∨ z = -9 := by
    have bound := Int.natAbs_le_of_dvd_ne_zero d (by decide)
    have lo : -9 ≤ z := by omega
    have hi : z ≤ 9 := by omega
    revert d
    interval_cases z <;> decide
  rw [← den]
  exact_mod_cast options r.num divides

/-- The right gap, before changing the digit. -/
def before (a b c : ℚ) : Plate := !![a,b; c,1]

/-- The matrix after conjugation on the two sides by different digits. -/
def after (a b c : ℚ) : Plate := !![a-c/2,2*b-1; c/2,1]

/-- Normalizing the two powers together. -/
theorem digit (a b c : ℚ) :
    after a b c * twice 0 = twice 1 * before a b c := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [after, before, twice] <;> ring

private theorem shape {a b c : ℚ} (off : c ≠ 0)
    (same : Commute (after a b c) (before a b c)) : a = 1+c ∧ b = 2/3 := by
  have row (i : Fin 2) := congrArg (fun M : Plate => M i 0) same.eq
  have first := row 0
  have last := row 1
  simp [after, before] at first last
  constructor
  · refine mul_left_cancel₀ off ?_
    linear_combination -2 * last
  · refine mul_left_cancel₀ off ?_
    linear_combination 2/3 * first

/-- Change of coordinate y = 1/(4x−2). -/
def chart : Plate := !![0,1; 4,-2]

/-- An integral trace ratio gives a mixed compact word or exactly the
reciprocal-slope-two transfer pair in the inverse direction. -/
theorem collapse {a b c : ℚ} (off : c ≠ 0)
    (same : Commute (after a b c) (before a b c))
    (live : (after a b c).det ≠ 0)
    (finite : (after a b c).trace = 0 →
      0 ≤ (before a b c).trace^2 * (before a b c).det)
    (integral : ∃ m : ℤ, (after a b c).trace^2 = m * (after a b c).det) :
    (∃ m : ℤ, ((after a b c)^2 * twice 0).trace^2 =
      m * ((after a b c)^2 * twice 0).det) ∨
    (chart * (after a b c).adjugate = (1/3:ℚ) • (upperShear 1 * chart) ∧
      chart * (twice 0).adjugate = !![2,0; -2,1] * chart) := by
  obtain ⟨rfl, rfl⟩ := shape off same
  obtain ⟨m, hm⟩ := integral
  have det : 1 + c/3 ≠ 0 := by
    convert live using 1
    simp [Matrix.det_fin_two, after]
    ring
  have tr : (2+c/2)^2 = (m:ℚ)*(1+c/3) := by
    simp [Matrix.trace_fin_two, Matrix.det_fin_two, after] at hm
    linear_combination hm
  let r := (1+c/3)⁻¹
  have unit : r * (1+c/3) = 1 := inv_mul_cancel₀ det
  have quad : r^2 + 9 = (↑(4*m-6) : ℚ) * r := by
    push_cast
    linear_combination 4*r^2 * tr +
      (4*m*r - 3*(2*r + 3*r*(1+c/3) + 3)) * unit
  rcases roots quad with h | h | h | h | h | h
  · rw [h] at unit
    exact (off (by linarith only [unit])).elim
  · have val : c = -2 := by rw [h] at unit; linarith only [unit]
    subst c
    exact Or.inl ⟨0, by norm_num [after, twice, sq, Matrix.trace_fin_two]⟩
  · have val : c = -8/3 := by rw [h] at unit; linarith only [unit]
    subst c
    right
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [chart, after, Matrix.adjugate_fin_two, upperShear]
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [chart, twice, Matrix.adjugate_fin_two]
  · have val : c = -6 := by rw [h] at unit; linarith only [unit]
    subst c
    exact Or.inl ⟨18, by norm_num [after, twice, sq, Matrix.trace_fin_two, Matrix.det_fin_two]⟩
  · have val : c = -4 := by rw [h] at unit; linarith only [unit]
    subst c
    have bad := finite (by norm_num [after, Matrix.trace_fin_two])
    norm_num [before, Matrix.trace_fin_two, Matrix.det_fin_two] at bad
  · have val : c = -10/3 := by rw [h] at unit; linarith only [unit]
    subst c
    exact Or.inl ⟨2, by norm_num [after, twice, sq, Matrix.trace_fin_two, Matrix.det_fin_two]⟩

end MatrixMortality.DigitTrace
