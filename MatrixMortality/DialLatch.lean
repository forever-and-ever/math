import Mathlib.Algebra.Order.Field.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The three-tick transfer

The shift exponents are part of the words. Comparing two primitive
inputs is unnecessary: the scale factors on the columns are nonzero.
-/

namespace MatrixMortality.DialLatch

open scoped Matrix
local notation "Plate" => Matrix (Fin 2) (Fin 2) ℚ
local notation "Column" => Fin 2 → ℚ

/-- Translation by one. -/
def shift : Plate := !![1,1;0,1]

/-- The shifted reciprocal at parameter two. -/
def turn : Plate := !![0,15;2,3]

/-- A gap of length k. -/
def gap (k : ℕ) := turn * shift^k

/-- The short return. -/
def tick := gap 5

/-- The long return. -/
def fork := gap 3 * turn

/-- A word starting with one translation. -/
def pulse := shift * gap 161 * turn * gap 1

/-- Guess j, then pay i more ticks. -/
def shot (i j : ℕ) := tick^i * fork * tick^j * pulse

private def Q : ℚ := -15/2
private def K : ℚ := 10/27
private def line (w : ℚ) : Column := ![15*w-15, 15*w+2]

/-- The column of index n. -/
def mark (n : ℕ) := line (K*Q^n)

/-- Vanishing of the two-column determinant. -/
def incident (u v : Column) : Prop := u 0 * v 1 = u 1 * v 0

theorem nonsingular : shift.det ≠ 0 ∧ turn.det ≠ 0 := by
  norm_num [shift, turn, Matrix.det_fin_two]

private theorem shifts (k : ℕ) : shift^k = !![1,(k : ℚ);0,1] := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [shift, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private theorem beat (w : ℚ) : tick *ᵥ line w = (-2 : ℚ) • line (Q*w) := by
  rw [tick, gap, shifts]
  funext i
  fin_cases i <;>
    simp [Q, line, turn, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring

private theorem run (j : ℕ) (w : ℚ) :
    tick^j *ᵥ line w = (-2 : ℚ)^j • line (Q^j*w) := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, beat, smul_smul,
      pow_succ, pow_succ', mul_assoc]

private theorem strike (w : ℚ) :
    fork *ᵥ line w = (12 : ℚ) • line (25/4*w-1) := by
  rw [fork, gap, shifts]
  funext i
  fin_cases i <;>
    simp [line, turn, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring

private theorem launcher : pulse = !![2100,15450;2010,14775] := by
  rw [pulse, gap, gap, shifts, shifts]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [shift, turn, Matrix.mul_apply, Fin.sum_univ_two]

private theorem launch (m : ℕ) :
    pulse *ᵥ mark m = (-675*K*Q^m) • line (-25 + 4/25*(Q^m)⁻¹) := by
  have h : Q^m ≠ 0 := pow_ne_zero m (by norm_num [Q])
  rw [launcher, mark]
  funext i
  fin_cases i <;> simp [line, Matrix.mulVec, dotProduct, Fin.sum_univ_two, K] <;>
    field_simp <;> ring

private theorem compare_lines {a : ℚ} (ha : a ≠ 0) (x y : ℚ) :
    incident (a • line x) (line y) ↔ x = y := by
  simp only [incident, line, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  constructor
  · intro h
    refine mul_left_cancel₀ (by positivity : (255:ℚ)*a ≠ 0) ?_
    linear_combination h
  · rintro rfl
    ring

private theorem scalar (i j m n : ℕ) :
    incident (shot i j *ᵥ mark m) (mark n) ↔
    Q^(i+j)*(K*Q^3 + ((Q^m)⁻¹ - (Q^j)⁻¹)) = K*Q^n := by
  have h : Q ≠ 0 := by norm_num [Q]
  have k : K ≠ 0 := by norm_num [K]
  rw [shot, ← Matrix.mulVec_mulVec, launch, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec,
    run, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, strike, Matrix.mulVec_smul, run,
    smul_smul, smul_smul, smul_smul, mark, compare_lines (by positivity)]
  have unit : Q^j * (Q^j)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ h)
  have weight : K*Q^3 = -625/4 := by norm_num [K, Q]
  rw [pow_add, weight]
  refine iff_of_eq (congrArg (fun z => z = K*Q^n) ?_)
  linear_combination Q^i * unit

private theorem small (m : ℕ) : |(Q^m)⁻¹| ≤ 1 := by
  rw [abs_inv, abs_pow, ← inv_pow]
  exact pow_le_one₀ (by positivity) (by norm_num [Q])

private theorem locked {n j : ℕ} {t : ℚ} (ht : |t| ≤ 2)
    (h : Q^j*(K*Q^3+t) = K*Q^n) : n = j + 3 := by
  have weight : K*Q^3 = -625/4 := by norm_num [K, Q]
  have eq : |Q|^j * |K*Q^3+t| = K * |Q|^n := by
    simpa only [abs_mul, abs_pow, abs_of_pos (show 0 < K by norm_num [K])]
      using congrArg abs h
  have a : 1 < |Q| := by norm_num [Q]
  have pos : 0 < K := by norm_num [K]
  have htick : 0 < |Q|^j := pow_pos (lt_trans zero_lt_one a) j
  have window : 154 < |K*Q^3+t| ∧ |K*Q^3+t| < 159 := by
    have bounds := abs_le.mp ht
    rw [weight, abs_of_neg (by linarith : (-625:ℚ)/4+t < 0)]
    constructor <;> linarith
  have low : |Q|^(j+2) < |Q|^n := by
    refine lt_of_mul_lt_mul_left ?_ pos.le
    rw [← eq, pow_add, mul_left_comm]
    exact mul_lt_mul_of_pos_left
      (lt_trans (by norm_num [Q, K] : K*|Q|^2 < 154) window.1) htick
  have high : |Q|^n < |Q|^(j+4) := by
    refine lt_of_mul_lt_mul_left ?_ pos.le
    rw [← eq, pow_add, mul_left_comm K]
    exact mul_lt_mul_of_pos_left
      (lt_trans window.2 (by norm_num [Q, K] : 159 < K*|Q|^4)) htick
  have l := (pow_right_strictMono₀ a).lt_iff_lt.mp low
  have u := (pow_right_strictMono₀ a).lt_iff_lt.mp high
  exact by omega

/-- A single incidence checks the guess and the total elapsed time. -/
theorem transfer (i j m n : ℕ) :
    incident (shot i j *ᵥ mark m) (mark n) ↔ m = j ∧ n = i+j+3 := by
  rw [scalar]
  constructor
  · intro h
    have bound : |(Q^m)⁻¹ - (Q^j)⁻¹| ≤ 2 :=
      (abs_sub _ _).trans (by linarith [small m, small j])
    have count := locked bound h
    have cancelled : (Q^m)⁻¹ = (Q^j)⁻¹ := by
      refine mul_left_cancel₀ (pow_ne_zero (i+j) (by norm_num [Q] : Q ≠ 0)) ?_
      have rhs : K*Q^n = Q^(i+j)*(K*Q^3) := by
        rw [count, pow_add]
        ring
      linear_combination h.trans rhs
    have agree : |Q|^m = |Q|^j := by
      simpa only [abs_pow] using congrArg abs (inv_injective cancelled)
    exact ⟨(pow_right_strictMono₀ (by norm_num [Q] : 1 < |Q|)).injective agree, count⟩
  · rintro ⟨rfl, rfl⟩
    rw [pow_add Q (i+m) 3]
    ring

end MatrixMortality.DialLatch
