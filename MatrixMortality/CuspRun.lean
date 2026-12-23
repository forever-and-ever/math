import MatrixMortality.TransitRun
import Mathlib.Tactic.Positivity

/-!
# Forward reciprocal words

The two letters are addition of one and x ↦ −1/(1+nx).
Repeat the reciprocal followed by a translation, then append
two reciprocals. The final bottom row ignores the repeat count.
-/

namespace MatrixMortality.Cusp

/-- Raw integer action; the constructors append letters in time order. -/
inductive Run (n p q : ℤ) : ℤ → ℤ → Prop where
  | start : Run n p q p q
  | shift {u v : ℤ} : Run n p q u v → Run n p q (u+v) v
  | turn {u v : ℤ} : Run n p q u v → Run n p q (-v) (n*u+v)

/-- Integer representatives of both endpoints may be rescaled.
The word itself still uses only the two forward letters. -/
def Hit (n p q x y : ℤ) : Prop :=
  ∃ i j : ℤ, i ≠ 0 ∧ j ≠ 0 ∧ Run n (i*p) (i*q) (j*x) (j*y)

variable {n p q u v x y : ℤ}

theorem Run.trans (past : Run n p q u v) (next : Run n u v x y) : Run n p q x y := by
  induction next with
  | start => exact past
  | shift _ ih => exact ih.shift
  | turn _ ih => exact ih.turn

theorem Run.scale (word : Run n p q x y) (i : ℤ) : Run n (i*p) (i*q) (i*x) (i*y) := by
  induction word with
  | start => exact .start
  | shift _ ih =>
    rw [mul_add]
    exact ih.shift
  | turn _ ih =>
    rw [mul_neg, mul_add, mul_left_comm i n]
    exact ih.turn

theorem Run.hit (word : Run n p q x y) : Hit n p q x y :=
  ⟨1, 1, one_ne_zero, one_ne_zero, by simpa using word⟩

theorem Hit.trans (past : Hit n p q u v) (next : Hit n u v x y) : Hit n p q x y := by
  obtain ⟨i, j, hi, hj, first⟩ := past
  obtain ⟨k, m, hk, hm, last⟩ := next
  refine ⟨k*i, j*m, mul_ne_zero hk hi, mul_ne_zero hj hm, ?_⟩
  rw [mul_assoc, mul_assoc, mul_assoc, mul_assoc]
  refine (first.scale k).trans ?_
  simpa only [mul_left_comm j k u, mul_left_comm j k v] using last.scale j

theorem translate (n : ℤ) (pos : 0 < q) (le : p ≤ x) (same : p ≡ x [ZMOD q]) :
    Hit n p q x q := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_add_fac.mp same
  have nonneg : 0 ≤ k := by
    by_contra neg
    have := mul_neg_of_pos_of_neg pos (show k < 0 by omega)
    omega
  have shift (i : ℕ) : Run n p q (p+q*i) q := by
    induction i with
    | zero => simpa using (Run.start (n := n) (p := p) (q := q))
    | succ i ih =>
      rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
      exact ih.shift
  rw [hk, ← Int.toNat_of_nonneg nonneg]
  exact (shift k.toNat).hit

/-- The column map (p,q) ↦ (−np−q,nq) reverses each letter up to scale. -/
theorem Run.reflect (word : Run n p q x y) (nz : n ≠ 0) :
    Hit n (-n*x-y) (n*y) (-n*p-q) (n*q) := by
  induction word with
  | start => exact Run.start.hit
  | @shift a b _ ih =>
    have step : Run n (-n*(a+b)-b) (n*b) (-n*a-b) (n*b) := by
      rw [show -n*a-b = -n*(a+b)-b+n*b by ring]
      exact Run.start.shift
    exact step.hit.trans ih
  | @turn a b _ ih =>
    have step : Hit n (-n*(-b)-(n*a+b)) (n*(n*a+b)) (-n*a-b) (n*b) := by
      refine ⟨1, n, one_ne_zero, nz, ?_⟩
      rw [one_mul, one_mul, show n*(-n*a-b) = -(n*(n*a+b)) by ring,
        show n*(n*b) = n*(-n*(-b)-(n*a+b)) + n*(n*a+b) by ring]
      exact Run.start.turn
    exact step.trans ih

theorem Hit.rescale {i j : ℤ} (word : Hit n (i*p) (i*q) (j*x) (j*y))
    (hi : i ≠ 0) (hj : j ≠ 0) : Hit n p q x y := by
  obtain ⟨a, b, ha, hb, raw⟩ := word
  refine ⟨a*i, b*j, mul_ne_zero ha hi, mul_ne_zero hb hj, ?_⟩
  simpa only [mul_assoc] using raw

theorem Hit.reflect (word : Hit n p q x y) (nz : n ≠ 0) :
    Hit n (-n*x-y) (n*y) (-n*p-q) (n*q) := by
  obtain ⟨i, j, hi, hj, raw⟩ := word
  refine Hit.rescale (i := j) (j := i) ?_ hj hi
  simp only [mul_sub, mul_left_comm j (-n), mul_left_comm i (-n), mul_left_comm j n,
    mul_left_comm i n]
  exact raw.reflect nz

/-- Geometric sum through the k-th power. -/
def weight (n : ℤ) : ℕ → ℤ
  | 0 => 1
  | k+1 => weight n k + n^(k+1)

theorem weight_lower (pos : 0 < n) (k : ℕ) : n^k ≤ weight n k := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    rw [weight]
    exact le_add_of_nonneg_left ((pow_pos pos _).le.trans ih)

/-- k copies of reciprocal-translation, followed by two reciprocals. -/
theorem fixedRow (n p q : ℤ) (k : ℕ) :
    let z := n*p+(1-n)*q
    Run n p q (-weight n k*z - n^(k+1)*q) z := by
  induction k generalizing p q with
  | zero =>
    convert (Run.start (n := n) (p := p) (q := q)).turn.turn using 1
    · rw [weight]
      ring
    · ring
  | succ k ih =>
    have step : Run n p q (n*p) (n*p+q) := by
      simpa using (Run.start (n := n) (p := p) (q := q)).turn.shift
    have row : n*(n*p)+(1-n)*(n*p+q) = n*p+(1-n)*q := by ring
    dsimp only
    refine step.trans ?_
    rw [weight, pow_succ n (k+1)]
    have next := ih (n*p) (n*p+q)
    dsimp only at next
    convert next using 1
    · rw [row]
      ring
    · exact row.symm

end MatrixMortality.Cusp
