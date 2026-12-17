import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Affine powers and simultaneous trace cancellation

A prime gives a one-way region for the two letters unless a single
intervening affine power can close the gap. To synchronize the local
returns we use a product of matrices approaching rank one and correct
one factor at a time.
-/

namespace MatrixMortality.ReturnClosure

/-- The first letter acts affinely. -/
def affine (v b x : ℚ) : ℚ := v*x+b

/-- Finite images starting immediately after the first nonaffine letter
has taken infinity to c. Division is total; under separation it never
encounters a zero denominator. -/
inductive Trail (v b c d r : ℚ) : ℚ → Prop
  | begin_at : Trail v b c d r c
  | step {x : ℚ} : Trail v b c d r x → Trail v b c d r (affine v b x)
  | turn {x : ℚ} : Trail v b c d r x → Trail v b c d r (c+d/(x-r))

variable {p : ℕ} [Fact p.Prime] {v b c d r x : ℚ}

local notation "N" => padicNorm p

private theorem distance (hv : N v = 1) (x y : ℚ) (n : ℕ) :
    N ((affine v b)^[n] x - (affine v b)^[n] y) = N (x-y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [affine, add_sub_add_right_eq_sub, ← mul_sub, padicNorm.mul, hv, one_mul]
    exact ih

/-- Without a compact-power return, every finite image stays away from the pole. -/
theorem Trail.separated (hv : N v = 1)
    (far : ∀ n : ℕ, N d < N ((affine v b)^[n] c - r)^2)
    (h : Trail v b c d r x) (n : ℕ) :
    N d < N ((affine v b)^[n] x - r)^2 := by
  induction h generalizing n with
  | begin_at => exact far n
  | step _ ih => exact ih (n+1)
  | @turn y _ ih =>
    have old : N d < N (y-r)^2 := ih 0
    have low : 0 < N (y-r) := by
      have nonneg := padicNorm.nonneg (p := p) (y-r)
      by_contra! le
      nlinarith [padicNorm.nonneg (p := p) d]
    have close : N (d/(y-r))^2 < N d ∨ d = 0 := by
      by_cases zero : d = 0
      · exact Or.inr zero
      have pos : 0 < N d := lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.nonzero zero).symm
      left
      rw [padicNorm.div, div_pow, div_lt_iff₀ (pow_pos low 2), pow_two]
      exact mul_lt_mul_of_pos_left old pos
    let f := (affine v b)^[n]
    have eq : N (f (c+d/(y-r)) - f c) = N (d/(y-r)) := by
      rw [show f = (affine v b)^[n] from rfl, distance hv, add_sub_cancel_left]
    have strict : N (f (c+d/(y-r)) - f c) < N (f c-r) := by
      rw [eq]
      have goal : N d < N (f c-r)^2 := far n
      have nonneg := padicNorm.nonneg (p := p) (f c-r)
      rcases close with small | zero
      · nlinarith
      · simp only [zero, zero_div, padicNorm.zero] at goal ⊢
        nlinarith
    have split := padicNorm.add_eq_max_of_ne strict.ne
    rw [sub_add_sub_cancel, max_eq_right strict.le] at split
    change N d < N (f (c+d/(y-r)) - r)^2
    rw [split]
    exact far n

section Trace

open Filter Matrix
open scoped Topology

variable {K : Type*} [Field K]

local notation "Plate" => Matrix (Fin 2) (Fin 2) K

/-- Limiting projection in coordinates adapted to the two eigenlines. -/
def cut : Plate := !![0,0;0,1]

private theorem sandwich (A : Plate) : cut * A * cut = A 1 1 • cut := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cut, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two]

/-- Collapse a cyclic product with arbitrary intervening matrices. -/
theorem collapse (l : List Plate) :
    trace ((l.map (cut * ·)).prod) = if l = [] then 2 else (l.map (· 1 1)).prod := by
  induction l with
  | nil => simp [trace, one_apply]
  | cons a l ih =>
    cases l with
    | nil => simp [trace, cut, Fin.sum_univ_two, vecMul, dotProduct]
    | cons b l =>
      simp only [List.map_cons, List.prod_cons, List.cons_ne_nil, ↓reduceIte] at ih ⊢
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, sandwich, Matrix.smul_mul,
        Matrix.smul_mul, trace_smul, smul_eq_mul, ih]

variable [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K]

/-- A transverse zero of the limiting trace gives an exact zero in
every sufficiently late product, with the parameter in any prescribed
neighborhood. -/
theorem tune {m : ℕ → Plate} {a b : Plate} {t : K} {U : Set K}
    (seq : Tendsto m atTop (𝓝 a)) (root : trace (a * (1 + t • b)) = 0)
    (slope : trace (a*b) ≠ 0) (region : U ∈ 𝓝 t) :
    ∀ᶠ n in atTop, ∃ u ∈ U, trace (m n * (1 + u • b)) = 0 := by
  have expand (x : Plate) (u : K) : trace (x * (1 + u • b)) =
      trace x + u * trace (x*b) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul]
  have ht : Tendsto (fun n => trace (m n)) atTop (𝓝 (trace a)) :=
    continuous_id.matrix_trace.continuousAt.tendsto.comp seq
  have hs : Tendsto (fun n => trace (m n * b)) atTop (𝓝 (trace (a*b))) :=
    (continuous_id.matrix_mul continuous_const).matrix_trace.continuousAt.tendsto.comp seq
  have balance : -trace a / trace (a*b) = t := by
    rw [expand] at root
    exact (div_eq_iff slope).mpr (by linear_combination -root)
  have parameter : Tendsto (fun n => -trace (m n) / trace (m n*b)) atTop (𝓝 t) := by
    simpa only [balance, Pi.div_apply] using! ht.neg.div hs slope
  have near := parameter.eventually (show ∀ᶠ u in 𝓝 t, u ∈ U from region)
  filter_upwards [near, hs.eventually_ne slope] with n inside nz
  refine ⟨_,inside,?_⟩
  rw [expand, div_mul_cancel₀ _ nz, add_neg_cancel]

end Trace

end MatrixMortality.ReturnClosure
