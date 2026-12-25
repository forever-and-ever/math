import MatrixMortality.Pressure
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-!
# Inside the critical shell

The same occurrence of the first letter shrinks the real interval
and increases the separation between numerators. Count both gains.
-/

namespace MatrixMortality.Pressure

/-- Outer letter first, so a prefix specifies a cylinder. -/
def value : List Bool → ℚ → ℚ
  | [], x => x
  | false :: w, x => 2/3 * value w x
  | true :: w, x => 3/5 * value w x + 1

private theorem slope (w : List Bool) (x y : ℚ) :
    value w x - value w y =
      (2/3)^w.count false * (3/5)^w.count true * (x-y) := by
  induction w with
  | nil => simp [value]
  | cons a w ih =>
    cases a <;> simp [value, pow_succ] <;>
      rw [← mul_sub, ih] <;> ring

private theorem dyadic {i j d : ℕ} {a k b : ℤ} {u : ℚ}
    (odd : Odd b) (den : b*u = k)
    (eq : (a : ℚ) = d * ((2/3)^i * (3/5)^j * u)) : 2^i ∣ a.natAbs := by
  let m := b * 3^i * 5^j
  have clear : a*m = 2^i * (d * 3^j * k : ℤ) := by
    have scaled : (a : ℚ)*(b*3^i*5^j) = 2^i * (d * 3^j * k) := by
      rw [eq, ← den, div_pow, div_pow]
      field_simp
    unfold m
    exact_mod_cast scaled
  have hm : Odd m := (odd.mul ((by decide : Odd (3 : ℤ)).pow)).mul
    ((by decide : Odd (5 : ℤ)).pow)
  have div : 2^i ∣ (a*m).natAbs :=
    Int.ofNat_dvd_left.mp (by rw [Nat.cast_pow, Nat.cast_ofNat]; exact ⟨_, clear⟩)
  rw [Int.natAbs_mul] at div
  exact (hm.natAbs.coprime_two_right.symm.pow_left i).dvd_of_dvd_mul_right div

/-- The outputs have distinct numerators on the grid of denominator d.
Inputs need only have difference integral at two. -/
theorem gap (w : List Bool) (x y : ℚ) (d : ℕ) (a : ℤ)
    (diff : a ≠ 0) (grid : (a : ℚ) = d * (value w x - value w y))
    (locality : ∃ k b : ℤ, Odd b ∧ (b : ℚ)*(x-y) = k) :
    1 ≤ d * (1/3 : ℚ)^w.count false * (3/5)^w.count true * |x-y| := by
  obtain ⟨k,b,odd,den⟩ := locality
  rw [slope] at grid
  have step := Nat.le_of_dvd (Int.natAbs_pos.mpr diff) (dyadic odd den grid)
  have raw : (2 : ℚ)^w.count false ≤ |(a : ℚ)| := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast step
  rw [grid, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg d),
    abs_of_pos (by positivity), show (2/3 : ℚ) = 2*(1/3) by norm_num, mul_pow] at raw
  refine (mul_le_mul_iff_right₀ (show (0 : ℚ) < 2^w.count false by positivity)).mp ?_
  rw [mul_one]
  exact raw.trans_eq (by ring)

end MatrixMortality.Pressure
