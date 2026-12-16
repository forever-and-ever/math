import MatrixMortality.ReturnHinge
import Mathlib.Tactic.LinearCombination

/-!
# A scalar recurrence for every wait

Separate the characteristic equation from the choice of a coordinate on
the line. The two coordinates of a homogeneous point are read in the same
moving frame, with the same scalar removed at every step.
-/

namespace MatrixMortality.ReturnHinge

open scoped Matrix
open ReturnFamily

/-- Cubic recurrence with the dominant coefficient scaled to one. -/
def stream (i j x y z : ℚ) : ℕ → ℚ
  | 0 => x
  | 1 => y
  | 2 => z
  | n+3 => stream i j x y z (n+2) - i * stream i j x y z (n+1) + j * stream i j x y z n

/-- The recurrence starts at the first of three consecutive samples. -/
def Follows (i j : ℚ) (D : ℕ → ℚ) : Prop :=
  ∀ n, D (n+3) = D (n+2) - i * D (n+1) + j * D n

theorem stream_follows (i j x y z : ℚ) : Follows i j (stream i j x y z) :=
  fun n => stream.eq_4 i j x y z n

/-- An affine point with denominator one. -/
def ray (z : ℚ) : Fin 2 → ℚ := ![z, 1]

/-- Homogeneous coordinates with origin y and step d. -/
def frame (y d l r : ℚ) : Fin 2 → ℚ := ![y*l+d*r, l]

theorem frame_line (y d l r : ℚ) (nz : l ≠ 0) :
    frame y d l r = l • ray (y+d*(r/l)) := by
  ext k
  fin_cases k <;> simp [frame,ray]
  field_simp

namespace Hinge

variable (p : Hinge)

/-- Trace of the clock, used to normalize the recurrence. -/
def theta := (1+p.a^2)*p.beta

/-- Coefficient two places back. -/
def loss := p.a^2*(1+p.h)/((1+p.a^2)*p.theta)

/-- Coefficient three places back. -/
def gain := p.h*p.a^2/((1+p.a^2)*p.theta^2)

private theorem cubic (diff : p.k ≠ p.c) :
    p.clock^3 = p.theta • p.clock^2 - (p.a^2*p.beta*(1+p.h)) • p.clock +
      (p.h*p.a^2*p.beta) • (1 : Square (Fin 3) ℚ) := by
  have gap := sub_ne_zero.mpr diff
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [clock,theta,beta,pow_succ,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    field_simp <;> ring

/-- The characteristic equation survives restriction to both interface coordinates. -/
theorem recurrence (diff : p.k ≠ p.c) (n : ℕ) :
    p.letter (n+3) = p.theta • p.letter (n+2) -
      (p.a^2*p.beta*(1+p.h)) • p.letter (n+1) + (p.h*p.a^2*p.beta) • p.letter n := by
  simp only [letter,returnMatrix,pow_add,p.cubic diff,pow_one,Matrix.mul_add,Matrix.mul_sub,
    Matrix.mul_smul,Matrix.mul_one,Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul]

private theorem propagate (_ht : p.theta ≠ 0) {l r : ℕ → ℚ}
    (hl : Follows p.loss p.gain l) (hr : Follows p.loss p.gain r)
    (y d c : ℚ) (n : ℕ) :
    (p.theta^(n+3)*c) • frame y d (l (n+3)) (r (n+3)) =
      p.theta • (p.theta^(n+2)*c) • frame y d (l (n+2)) (r (n+2)) -
      (p.a^2*p.beta*(1+p.h)) • (p.theta^(n+1)*c) • frame y d (l (n+1)) (r (n+1)) +
      (p.h*p.a^2*p.beta) • (p.theta^n*c) • frame y d (l n) (r n) := by
  have square : 1+p.a^2 ≠ 0 := by positivity
  have i : p.theta^2 * p.loss = p.a^2*p.beta*(1+p.h) := by
    unfold loss
    field_simp
    simp only [theta]
    ring
  have j : p.theta^3 * p.gain = p.h*p.a^2*p.beta := by
    unfold gain
    field_simp
    simp only [theta]
    ring
  rw [← i,← j,hl,hr]
  ext k
  fin_cases k <;> simp [frame,pow_add] <;> ring

/-- Three normalized frames determine all the remaining return images. -/
theorem frames (diff : p.k ≠ p.c) (ht : p.theta ≠ 0) {l r : ℕ → ℚ}
    (hl : Follows p.loss p.gain l) (hr : Follows p.loss p.gain r)
    {z y d c : ℚ}
    (first : p.letter 1 *ᵥ ray z = c • frame y d (l 0) (r 0))
    (second : p.letter 2 *ᵥ ray z = (p.theta*c) • frame y d (l 1) (r 1))
    (third : p.letter 3 *ᵥ ray z = (p.theta^2*c) • frame y d (l 2) (r 2))
    (n : ℕ) : p.letter (n+1) *ᵥ ray z = (p.theta^n*c) • frame y d (l n) (r n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simpa using first
    | 1 => simpa using second
    | 2 => exact third
    | m+3 =>
      rw [show m+3+1=m+1+3 from rfl,p.recurrence diff,Matrix.add_mulVec,
        Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,
        ih (m+2) (by omega),ih (m+1) (by omega),ih m (by omega)]
      exact (p.propagate ht hl hr y d c m).symm

end Hinge
end MatrixMortality.ReturnHinge
