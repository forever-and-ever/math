import MatrixMortality.CyclicCuts
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Traces at both ends of the substitution tree

Use the same normalization twice, first at small determinants and then
at large arguments of the resulting polynomials. If the two child traces
agree with one plus determinant to a prescribed precision, the parent
does too, provided the product of the determinants is below that precision.
-/

namespace MatrixMortality.TraceTail

open Filter Topology Matrix

local notation "Plane" => Matrix (Fin 2) (Fin 2) ℝ

/-- One binary substitution preserves the commutator quotient. -/
theorem preserve (A B : Plane) (K : ℝ)
    (parent : (A * B - B * A).det = K * A.det * B.det) :
    (A * (A * B) - A * B * A).det = K * A.det * (A * B).det := by
  have identity : A * (A * B) - A * B * A = A * (A * B - B * A) := by
    rw [mul_sub, Matrix.mul_assoc A B A]
  rw [identity, det_mul, parent, det_mul]
  ring

/-- The two normalized invariants of one block. -/
structure Block where
  /-- Trace after scaling the matrix. -/
  t : ℕ → ℝ
  /-- Determinant after the same scaling. -/
  d : ℕ → ℝ
  trace : Tendsto t atTop (𝓝 1)
  shrink : Tendsto d atTop (𝓝 0)

/-- The missing block is B. Only the product trace, not its matrix,
is needed to reverse a step. -/
def Join (K : ℝ) (A B C : Block) : Prop :=
  ∀ i, C.d i = A.d i * B.d i ∧
    A.t i * B.t i * C.t i - C.t i ^ 2 - A.t i ^ 2 * B.d i -
      B.t i ^ 2 * A.d i + 4 * A.d i * B.d i = K * A.d i * B.d i

/-- The error compared with one plus determinant, at the scale r. -/
def Fits (r : ℕ → ℝ) (A : Block) : Prop :=
  Tendsto (fun i => r i * (A.t i - (1 + A.d i))) atTop (𝓝 0)

variable {K : ℝ} {r : ℕ → ℝ} {A B C : Block}

private theorem isolate (step : Join K A B C) (r : ℕ → ℝ) (i : ℕ) :
    (A.t i * C.t i - A.d i * (B.t i + (1 + B.d i))) *
        (r i * (B.t i - (1 + B.d i))) =
      K * (r i * C.d i) -
      ((1 + B.d i) * C.t i - B.d i * (A.t i + (1 + A.d i))) *
        (r i * (A.t i - (1 + A.d i))) -
      ((1 + A.d i) * (1 + B.d i) - C.t i - (1 + C.d i)) *
        (r i * (C.t i - (1 + C.d i))) := by
  rw [(step i).1]
  linear_combination r i * (step i).2

/-- Errors can be transported backwards without loss at any fixed scale. -/
theorem restore (step : Join K A B C) (small : Tendsto (fun i => r i * C.d i) atTop (𝓝 0))
    (ha : Fits r A) (hc : Fits r C) : Fits r B := by
  have one : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have coef : Tendsto (fun i => A.t i * C.t i - A.d i * (B.t i + (1 + B.d i)))
      atTop (𝓝 1) := by
    simpa using (A.trace.mul C.trace).sub (A.shrink.mul (B.trace.add (one.add B.shrink)))
  have left := ((one.add B.shrink).mul C.trace).sub
    (B.shrink.mul (A.trace.add (one.add A.shrink)))
  have right := (((one.add A.shrink).mul (one.add B.shrink)).sub C.trace).sub (one.add C.shrink)
  have zero : Tendsto (fun i => (A.t i * C.t i - A.d i * (B.t i + (1 + B.d i))) *
      (r i * (B.t i - (1 + B.d i)))) atTop (𝓝 0) := by
    simp_rw [isolate step r]
    simpa using ((small.const_mul K).sub (left.mul ha)).sub (right.mul hc)
  have limit := (zero.div coef one_ne_zero)
  rw [zero_div] at limit
  refine limit.congr' ?_
  filter_upwards [coef.eventually_ne one_ne_zero] with i hi
  exact mul_div_cancel_left₀ _ hi

/-- At every depth retain either member and adjoin the product.
Any desired precision achieved sufficiently far down reaches the root. -/
theorem recover (K : ℝ) (r : ℕ → ℝ) (X Y : ℕ → Block)
    (path : ∀ n, (X (n+1) = X n ∧ Join K (X n) (Y n) (Y (n+1))) ∨
      (X (n+1) = Y n ∧ Join K (Y n) (X n) (Y (n+1))))
    (small : ∀ n, Tendsto (fun i => r i * (Y (n+1)).d i) atTop (𝓝 0))
    (m : ℕ) (hx : Fits r (X m)) (hy : Fits r (Y m)) : Fits r (X 0) ∧ Fits r (Y 0) := by
  induction m with
  | zero => exact ⟨hx, hy⟩
  | succ n ih =>
    rcases path n with ⟨keep, step⟩ | ⟨keep, step⟩
    · have first : Fits r (X n) := keep ▸ hx
      exact ih first (restore step (small n) first hy)
    · have second : Fits r (Y n) := keep ▸ hx
      exact ih (restore step (small n) second hy) second

end MatrixMortality.TraceTail
