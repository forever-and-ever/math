import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! # Binary switches at arbitrary delays

Coordinates V and y satisfy V = 1/(1-y). The columns for y work
without a division, including at y = 1. The matrices act in the
forward direction, so the register increment runs right to left.
-/

namespace MatrixMortality.ClockSwitch

open scoped Matrix
local notation "Plate" => Matrix (Fin 2) (Fin 2) ℚ

private def r : ℚ := 3 + 1/10009
private def v := r+3
private def H := r*v
private def c := 1/(r*H)

/-- Letter 0. -/
def turn : Plate :=
  (r+2)⁻¹ • !![H,1;2*H,1-(r+1)*v]

/-- Letter 1. -/
def fire : Plate := c • !![1,0;r,-r]

/-- The fast clock 0010. -/
def tick := turn*turn*fire*turn

/-- The end of a reading, 01010. -/
def pulse := turn*fire*turn*fire*turn

/-- Place one firing with h ticks to follow. -/
def shot (n h : ℕ) := tick^(n-h)*fire*tick^h*pulse

/-- The value left by a firing h places back. -/
def mark (h : ℕ) := c / v^h

/-- The reading with n ticks and signal E. -/
def target (n : ℕ) (E : ℚ) : Fin 2 → ℚ :=
  ![mark n, 1+mark n-E]

private def line (y : ℚ) : Fin 2 → ℚ := ![1,1-y]

theorem nonsingular : turn.det ≠ 0 ∧ fire.det ≠ 0 := by
  norm_num [turn, fire, Matrix.det_fin_two, c, H, v, r]

private theorem tick_matrix : tick = !![1,0;1-v,v] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [tick, fire, turn, c, H, v, r, Matrix.mul_apply, Fin.sum_univ_two]

private theorem pulse_matrix : pulse = c • !![0,1;H,1-H] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pulse, fire, turn, c, H, v, r, Matrix.mul_apply, Fin.sum_univ_two]

private theorem clock (n : ℕ) (x y : ℚ) :
    tick^n *ᵥ ![x,x-y] = ![x,x-v^n*y] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, tick_matrix, pow_succ]
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

private theorem clock_line (n : ℕ) (y : ℚ) :
    tick^n *ᵥ line y = line (v^n*y) := clock n 1 y

private theorem launch (x y : ℚ) :
    pulse *ᵥ ![x,y] = c • ![y, y-H*(y-x)] := by
  rw [pulse_matrix, Matrix.smul_mulVec]
  congr 1
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private theorem firing (y : ℚ) :
    fire *ᵥ line y = c • line (1-r*y) := by
  rw [fire, Matrix.smul_mulVec]
  congr 1
  funext i
  fin_cases i <;> simp [line, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private theorem weight (n : ℕ) : v^n * mark n = c := by
  have hv : v ≠ 0 := by norm_num [v, r]
  unfold mark
  field_simp

/-- The pulse subtracts precisely one mark, with no restriction on the suffix. -/
theorem read {n h : ℕ} (le : h ≤ n) (x : ℚ) :
    shot n h *ᵥ ![x,1] = (c*v^n) • target n (x+mark h) := by
  have eq : pulse *ᵥ ![x,1] = c • line (H*(1-x)) := launch x 1
  rw [shot, ← Matrix.mulVec_mulVec, eq, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec,
    clock_line, ← Matrix.mulVec_mulVec, firing, Matrix.mulVec_smul, clock_line, smul_smul]
  have shift : v^n = v^(n-h)*v^h := by rw [← pow_add, Nat.sub_add_cancel le]
  have unit : c*r*H = 1 := by norm_num [c, H, v, r]
  funext i
  fin_cases i
  · simp [line, target, mul_assoc, weight]
  · simp [line, target]
    rw [mul_assoc c (v^n), mul_sub (v^n), mul_add (v^n), mul_add (v^n), weight,
      mul_one, shift, mul_assoc _ _ (mark h), weight]
    linear_combination c * v^(n-h) * v^h * (1-x) * unit

private theorem funded (m : ℕ) (t : ℚ) :
    shot m m *ᵥ ![t,mark m+t] = c^2 • ![mark m+t,1] := by
  have head : tick^m *ᵥ ![mark m+t, mark m+t-H*(mark m+t-t)] =
      ![mark m+t, mark m+t-H*c] := by
    rw [clock, add_sub_cancel_right, mul_left_comm, weight]
  rw [shot, Nat.sub_self, pow_zero, one_mul, ← Matrix.mulVec_mulVec, launch,
    Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, head, fire, Matrix.smul_mulVec,
    smul_smul, sq]
  congr 1
  funext i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, c, H, v, r]
  ring

/-- Whichever mark fires first, the other scales the tail. -/
theorem switch {n h : ℕ} (le : h ≤ n) (m : ℕ) (t : ℚ) :
    (shot n h * shot m m) *ᵥ ![t,mark m+t] =
      (c^3*v^n) • target n (mark h+mark m+t) := by
  rw [← Matrix.mulVec_mulVec, funded, Matrix.mulVec_smul, read le, smul_smul,
    show c^2*(c*v^n) = c^3*v^n by ring, show mark m+t+mark h = mark h+mark m+t by ring]

/-- The same payload connects to the next switch at different clock counts
according to which mark was left. -/
theorem relay {k m : ℕ} (le : m ≤ k) {E : ℚ} (valid : E ≠ 1) :
    let t := mark 0 * mark k / (1-E)
    (1-E) • ![t, mark m+t] = mark m • target (k-m) E := by
  have ratio : mark m * mark (k-m) = mark 0 * mark k := by
    unfold mark
    rw [pow_zero, div_one, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le le]
    ring
  have nz : 1-E ≠ 0 := sub_ne_zero.mpr valid.symm
  dsimp only
  funext i
  fin_cases i
  · simp [target, ratio, mul_div_cancel₀ _ nz]
  · simp [target, mul_add, mul_sub, ratio, mul_div_cancel₀ _ nz]
    ring

private def center := v/(1+H)
private def base := (r*v^2+1)/(1+H)^2
private def headway := r^2*(r+2)*v^3/(1+H)^2

/-- The nine fixed letters 000100110 used after the slow clock. -/
def rise := turn*turn*turn*fire*turn*turn*fire*fire*turn

/-- Homogeneous register at index n. -/
def counter (n : ℕ) := line (base+headway*(-H)^n)

private theorem drift (n : ℕ) (x : ℚ) :
    (tick*fire)^n *ᵥ line (center+x) =
      c^n • line (center+(-H)^n*x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec,
      firing, Matrix.mulVec_smul, ← pow_one tick, clock_line, pow_one, smul_smul, pow_succ,
      pow_succ]
    have fixed : v - H*center = center := by norm_num [center,H,v, r]
    congr 2
    rw [mul_sub, mul_one, ← mul_assoc, show v*r = H by rw [H, mul_comm]]
    linear_combination fixed

private theorem landing (x : ℚ) (nz : x ≠ 0) :
    rise *ᵥ line (base+headway*(x*(-H))) =
      (v^2*x) • line (center + (headway+(base-center)/x)) := by
  have tab : rise *ᵥ line (base+headway*(x*(-H))) =
      ![v^2*x, v^2*(x*(1-center-headway)-(base-center))] := by
    funext i
    fin_cases i <;> norm_num [rise, turn, fire, r, v, H, c, line, base, headway, center,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  rw [tab]
  funext i
  fin_cases i <;> simp [line]
  field_simp
  ring

/-- The same binary pair increments an unbounded register in the inverse direction. -/
theorem increment (n : ℕ) :
    ((tick*fire)^n * rise) *ᵥ counter (n+1) =
      (v^2*(-H)^n*c^n) • counter n := by
  have nz : (-H)^n ≠ 0 := pow_ne_zero _ (by norm_num [H,v, r])
  rw [counter, pow_succ, ← Matrix.mulVec_mulVec, landing _ nz, Matrix.mulVec_smul,
    drift, smul_smul, counter]
  congr 2
  field_simp
  ring

end MatrixMortality.ClockSwitch
