import MatrixMortality.PrimitiveResidue
import Mathlib.Tactic.LinearCombination

/-!
# A rational line whose only address counts upwards

The matrices are strictly positive. In the coordinate
y = (u+v)/(2u−v), a tick quadruples and a pulse lands below one.
Peeling a run followed by a pulse increases the required run by one.
-/

namespace MatrixMortality.Ratchet

open PrimitiveResidue
open scoped Matrix

/-- False is a tick; true is the pulse. -/
def letter : Bool → Letter
  | false => !![2, 1; 2, 3]
  | true => !![20, 22; 6, 13]

theorem determinant (a : Bool) : (letter a).det = if a then 128 else 4 := by
  cases a <;> norm_num [letter, Matrix.det_fin_two]

/-- Integral columns for the register lines. -/
def seed (n : ℕ) : Column := ![32*4^n+31, 64*4^n-34]

/-- The primitive sum height is linear in the register value 4ⁿ. -/
theorem height (n : ℕ) : ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ IsCoprime a b ∧
    seed n = (3 : ℤ) • ![a, b] ∧ a+b = 32*4^n-1 := by
  have thirds (j : ℕ) : ∃ a : ℤ, 3*a = 32*4^j+31 := by
    induction j with
    | zero => exact ⟨21, by norm_num⟩
    | succ j ih =>
      obtain ⟨a, eq⟩ := ih
      exact ⟨4*a-31, by rw [pow_succ]; linear_combination 4*eq⟩
  obtain ⟨a, eq⟩ := thirds n
  have low := one_le_pow₀ (n := n) (by norm_num : (1 : ℤ) ≤ 4)
  refine ⟨a, 2*a-32, by omega, by omega, ?_, ?_, by omega⟩
  · exact ⟨2*(4^n+1)-3, -(4^n+1), by linear_combination -eq⟩
  · ext i
    fin_cases i <;> simp [seed] <;> omega

/-- Products in matrix order: the last letter acts first. -/
def orbit : List Bool → Column → Column
  | [], v => v
  | a :: w, v => letter a *ᵥ orbit w v

/-- Equality of lines with the queried orientation of the two endpoints. -/
def Hit (m n : ℕ) (w : List Bool) : Prop :=
  (orbit w (seed m)) 0 * seed n 1 = (orbit w (seed m)) 1 * seed n 0

/-- The next block uses one more tick. -/
def chant (n : ℕ) : ℕ → List Bool
  | 0 => []
  | k+1 => List.replicate n false ++ true :: chant (n+1) k

theorem length (n k : ℕ) : 2*(chant n k).length = k*(2*n+k+1) := by
  induction k generalizing n with
  | zero => simp [chant]
  | succ k ih =>
    simp only [chant, List.length_append, List.length_replicate, List.length_cons]
    linear_combination ih (n+1)

private def reg (n : ℕ) : ℚ := 4^n-1/32
private def pulse (y : ℚ) := (32*y-3)/(1+32*y)

private def read : List Bool → ℚ → ℚ
  | [], y => y
  | false :: w, y => 4 * read w y
  | true :: w, y => pulse (read w y)

private def Shows (v : Column) (y : ℚ) :=
  0 < 2*(v 0 : ℚ)-v 1 ∧ (v 0 : ℚ)+v 1 = y*(2*v 0-v 1)

variable {m n : ℕ} {u v : Column} {x y : ℚ}

private theorem toll (n : ℕ) : (3 : ℚ)/4 ≤ reg n := by
  unfold reg
  linarith only [one_le_pow₀ (n := n) (by norm_num : (1 : ℚ) ≤ 4)]

private theorem range (h : 3/4 ≤ y) : 3/4 ≤ pulse y ∧ pulse y < 1 := by
  have pos : 0 < 1+32*y := by linarith
  exact ⟨(le_div_iff₀ pos).mpr (by linarith), (div_lt_iff₀ pos).mpr (by linarith)⟩

private theorem high (w : List Bool) (h : 3/4 ≤ y) : 3/4 ≤ read w y := by
  induction w with
  | nil => exact h
  | cons a w ih =>
    cases a with
    | false => rw [read]; linarith only [ih]
    | true => exact (range ih).1

private theorem initial (n : ℕ) : Shows (seed n) (reg n) := by
  simp [Shows, seed, reg]
  constructor
  · linarith
  · ring

private theorem track (w : List Bool) (h : Shows v y) (bound : 3/4 ≤ y) :
    Shows (orbit w v) (read w y) := by
  induction w with
  | nil => exact h
  | cons a w ih =>
    obtain ⟨p, eq⟩ := ih
    have base : 0 < 1+32*read w y := by linarith only [high w bound]
    have pos := mul_pos base p
    cases a with
    | false =>
      simp [Shows, orbit, letter, Matrix.mulVec, dotProduct, Fin.sum_univ_two, read]
      constructor
      · linarith only [p]
      · linear_combination 4*eq
    | true =>
      simp [Shows, orbit, letter, Matrix.mulVec, dotProduct, Fin.sum_univ_two, read, pulse]
      constructor
      · linarith only [pos, eq]
      · rw [div_mul_eq_mul_div, eq_div_iff base.ne']
        linear_combination 128*eq

private theorem parallel (a : Shows u x) (b : Shows v y) :
    u 0*v 1 = u 1*v 0 ↔ x = y := by
  have cross : (x-y)*(2*(u 0 : ℚ)-u 1)*(2*(v 0 : ℚ)-v 1) =
      3*((u 1 : ℚ)*v 0-u 0*v 1) := by
    linear_combination -(2*(v 0 : ℚ)-v 1)*a.2 + (2*(u 0 : ℚ)-u 1)*b.2
  constructor
  · intro same
    have zero : x-y = 0 := by
      refine (mul_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_right b.1.ne')).resolve_right a.1.ne'
      rw [cross, sub_eq_zero.mpr (by exact_mod_cast same.symm), mul_zero]
    exact sub_eq_zero.mp zero
  · intro same
    have eq : (u 0 : ℚ)*v 1 = u 1*v 0 := by
      have zero : 0 = 3*((u 1 : ℚ)*v 0-u 0*v 1) := by simpa only
        [same, sub_self, zero_mul] using cross
      linarith only [zero]
    exact_mod_cast eq

private theorem fire (n : ℕ) : 4^n * pulse (reg (n+1)) = reg n := by
  unfold pulse reg
  rw [pow_succ, ← mul_div_assoc, div_eq_iff]
  · ring
  · linarith only [show 0 < (4 : ℚ)^n by positivity]

private theorem unique (a : 3/4 ≤ x) (b : 3/4 ≤ y) (eq : pulse x = pulse y) : x = y := by
  have h := (div_eq_div_iff (by linarith : 1+32*x ≠ 0) (by linarith : 1+32*y ≠ 0)).mp eq
  linarith only [h]

private theorem force (j n : ℕ) (a : 3/4 ≤ y) (b : y < 1)
    (eq : 4^j*y = reg n) : j = n := by
  have pos : 0 < (4 : ℚ)^j := by positivity
  have target : 4^j*y = 4^n-1/32 := eq
  have gap {i k : ℕ} (h : i < k) : (4 : ℚ)^i*4 ≤ 4^k := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) h
  rcases lt_trichotomy j n with left | same | right
  · linarith only [gap left, target, mul_lt_mul_of_pos_left b pos,
      one_le_pow₀ (n := j) (by norm_num : (1 : ℚ) ≤ 4)]
  · exact same
  · linarith only [gap right, target, mul_le_mul_of_nonneg_left a pos.le, pos]

private theorem stop (j : ℕ) (eq : 4^j*reg m = reg n) : j = 0 ∧ m = n := by
  have cleared : (4 : ℚ)^j * (32*4^m-1) = 32*4^n-1 := by
    have target : 4^j * ((4 : ℚ)^m-1/32) = 4^n-1/32 := eq
    linear_combination 32*target
  have integral : (4 : ℤ)^j * (32*4^m-1) = 32*4^n-1 := by exact_mod_cast cleared
  have done : j = 0 := by
    cases j with
    | zero => rfl
    | succ j =>
      have bad : (4 : ℤ) * (4^j * (32*4^m-1)) = 32*4^n-1 := by
        simpa only [pow_succ', mul_assoc] using integral
      omega
  have same : (4 : ℚ)^m = 4^n := by simpa [done, reg] using eq
  exact ⟨done, (pow_right_strictMono₀ (by norm_num : (1 : ℚ) < 4)).injective same⟩

private theorem parse (w : List Bool) (j : ℕ) (eq : 4^j*read w (reg m) = reg n) :
    ∃ k, m = n+k ∧ List.replicate j false ++ w = chant n k := by
  induction w generalizing j n with
  | nil =>
    obtain ⟨rfl, rfl⟩ := stop j eq
    exact ⟨0, by simp [chant]⟩
  | cons a w ih =>
    cases a with
    | false =>
      have next : 4^(j+1)*read w (reg m) = reg n := by rw [pow_succ, mul_assoc]; exact eq
      simpa only [List.replicate_succ', List.append_assoc, List.singleton_append]
        using ih (j+1) next
    | true =>
      obtain ⟨lower, upper⟩ := range (high w (toll m))
      have matchRun := force j n lower upper eq
      subst j
      have fired : read w (reg m) = reg (n+1) :=
        unique (high w (toll m)) (toll _) (mul_left_cancel₀ (by positivity : (4 : ℚ)^n ≠ 0)
          (eq.trans (fire n).symm))
      obtain ⟨k, step, key⟩ := ih 0 (n := n+1) (by simpa using fired)
      exact ⟨k+1, by omega, by simp [chant, ← key]⟩

private theorem play (n k : ℕ) : read (chant n k) (reg (n+k)) = reg n := by
  have times (a : ℕ) (w : List Bool) (x : ℚ) :
      read (List.replicate a false ++ w) x = 4^a*read w x := by
    induction a with
    | zero => simp
    | succ a ih => rw [List.replicate_succ, List.cons_append, read, ih, pow_succ', mul_assoc]
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [chant, times, read, show n+(k+1) = (n+1)+k by omega, ih, fire]

/-- The entire unrestricted language between two register lines. -/
theorem language (m n : ℕ) (w : List Bool) :
    Hit m n w ↔ ∃ k, m = n+k ∧ w = chant n k := by
  rw [Hit, parallel (track w (initial m) (toll m)) (initial n)]
  constructor
  · intro eq
    simpa using parse w 0 (n := n) (m := m) (by simpa using eq)
  · rintro ⟨k, rfl, rfl⟩
    exact play n k

end MatrixMortality.Ratchet
