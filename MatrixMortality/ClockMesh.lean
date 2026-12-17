import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.LinearCombination

/-!
# Spacing in a two-row clock

The rows are coefficient sequences. After a constant change of coordinates,
the first row acquires a monomial factor. A change preserving the leading
line must also preserve the opposite line. Under this hypothesis every
spacing common to the two output rows already holds in the input rows.
-/

namespace MatrixMortality.ClockMesh

variable {K : Type} [Field K]

/-- All occupied positions belong to one residue class. Modulus zero
requires at most one occupied position. -/
def Spaced (n : ℕ) (f : ℕ → K) : Prop :=
  ∀ ⦃i j⦄, f i ≠ 0 → f j ≠ 0 → i ≡ j [MOD n]

/-- The combined support of two rows ends by position n. -/
def Ends (n : ℕ) (f g : ℕ → K) : Prop :=
  ∀ ⦃i⦄, f i ≠ 0 ∨ g i ≠ 0 → i ≤ n

/-- Coefficient equations on the occupied side of the shift.
No condition on the unused initial positions of the top row is needed. -/
structure Step (f g u v : ℕ → K) where
  /-- Weight from the top row to itself. -/
  a : K
  /-- Weight from the bottom row to the top. -/
  b : K
  /-- Weight from the top row to the bottom. -/
  c : K
  /-- Weight from the bottom row to itself. -/
  d : K
  /-- Degree gained by the top row. -/
  shift : ℕ
  det : a*d ≠ b*c
  base : f 0 = 0
  lead : g 0 ≠ 0
  stays : d ≠ 0
  aligned : b = 0 → c = 0
  top : ∀ i, u (i+shift) = a*f i+b*g i
  bottom : ∀ i, v i = c*f i+d*g i

namespace Step

variable {f g u v : ℕ → K} {n : ℕ} (s : Step f g u v)

private theorem live (i : ℕ) (hit : f i ≠ 0 ∨ g i ≠ 0) :
    u (i+s.shift) ≠ 0 ∨ v i ≠ 0 := by
  by_contra! vanished
  rw [s.top, s.bottom] at vanished
  have nz := sub_ne_zero.mpr s.det
  rcases hit with hf | hg
  · refine mul_ne_zero nz hf ?_
    linear_combination s.d * vanished.1 - s.b * vanished.2
  · refine mul_ne_zero nz hg ?_
    linear_combination s.a * vanished.2 - s.c * vanished.1

include s in
theorem ends (h : Ends n u v) : Ends n f g := by
  intro i hit
  rcases s.live i hit with hu | hv
  · exact (Nat.le_add_right i s.shift).trans (h (.inl hu))
  · exact h (.inr hv)

include s in
private theorem across (turn : s.b ≠ 0) (hu : Spaced n u) (hv : Spaced n v)
    (i : ℕ) (hit : f i ≠ 0 ∨ g i ≠ 0) : i ≡ 0 [MOD n] := by
  rcases s.live i hit with top | bottom
  · have start : u (0+s.shift) ≠ 0 := by
      rw [s.top, s.base, mul_zero, zero_add]
      exact mul_ne_zero turn s.lead
    exact Nat.ModEq.add_right_cancel' s.shift (hu top start)
  · have start : v 0 ≠ 0 := by
      rw [s.bottom, s.base, mul_zero, zero_add]
      exact mul_ne_zero s.stays s.lead
    exact hv bottom start

include s in
theorem spacing (hu : Spaced n u) (hv : Spaced n v) : Spaced n f ∧ Spaced n g := by
  by_cases zero : s.b = 0
  · have nz : s.a ≠ 0 := fun h => s.det (by rw [h, zero, zero_mul, zero_mul])
    have up (i : ℕ) (h : f i ≠ 0) : u (i+s.shift) ≠ 0 := by
      rw [s.top, zero, zero_mul, add_zero]
      exact mul_ne_zero nz h
    have down (i : ℕ) (h : g i ≠ 0) : v i ≠ 0 := by
      rw [s.bottom, s.aligned zero, zero_mul, zero_add]
      exact mul_ne_zero s.stays h
    exact ⟨fun i j hi hj => Nat.ModEq.add_right_cancel' s.shift (hu (up i hi) (up j hj)),
      fun i j hi hj => hv (down i hi) (down j hj)⟩
  · have bound := s.across zero hu hv
    exact ⟨fun i j hi hj => (bound i (.inl hi)).trans (bound j (.inl hj)).symm,
      fun i j hi hj => (bound i (.inr hi)).trans (bound j (.inr hj)).symm⟩

include s in
theorem rigid (hu : Spaced 0 u) (hv : Spaced 0 v) (varies : ¬Ends 0 f g) :
    s.b = 0 ∧ s.c = 0 := by
  have zero : s.b = 0 := by
    by_contra turn
    refine varies (fun i hit => ?_)
    have h := s.across turn hu hv i hit
    simpa [Nat.ModEq] using h
  exact ⟨zero, s.aligned zero⟩

end Step
end MatrixMortality.ClockMesh
