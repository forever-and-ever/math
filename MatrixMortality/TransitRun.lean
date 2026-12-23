import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Directed words with fixed bottom rows

The number of B letters is arbitrary. No inverses or negative
translations are available. The formulas retain the exact scalar
relating the raw output to the chosen column.
-/

namespace MatrixMortality.Transit

/-- Raw action of T and B, in chronological order. -/
inductive Run (n p q : ℤ) : ℤ → ℤ → Prop where
  | start : Run n p q p q
  | shift {x y : ℤ} : Run n p q x y → Run n p q (x+y) y
  | bend {x y : ℤ} : Run n p q x y → Run n p q (n*x) (y-n*x)

/-- A projective hit with a nonzero integer multiplier. -/
def Hit (n p q x y : ℤ) : Prop := ∃ k : ℤ, k ≠ 0 ∧ Run n p q (k*x) (k*y)

section

variable {n p q u v x y : ℤ}

theorem Run.trans (past : Run n p q u v) (next : Run n u v x y) : Run n p q x y := by
  induction next with
  | start => exact past
  | shift _ ih => exact ih.shift
  | bend _ ih => exact ih.bend

theorem Run.scale (word : Run n p q x y) (k : ℤ) : Run n (k*p) (k*q) (k*x) (k*y) := by
  induction word with
  | start => exact .start
  | shift _ ih =>
    rw [mul_add]
    exact ih.shift
  | bend _ ih =>
    rw [mul_sub, mul_left_comm k n]
    exact ih.bend

theorem Hit.trans (past : Hit n p q u v) (next : Hit n u v x y) : Hit n p q x y := by
  obtain ⟨a, ha, first⟩ := past
  obtain ⟨b, hb, last⟩ := next
  refine ⟨a*b, mul_ne_zero ha hb, ?_⟩
  rw [mul_assoc, mul_assoc]
  exact first.trans (last.scale a)

theorem translate (n : ℤ) (pos : 0 < q) (le : p ≤ x) (same : p ≡ x [ZMOD q]) :
    Run n p q x q := by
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
  exact shift k.toNat

theorem Hit.finish (past : Hit n p q u v) (pos : 0 < v) (le : u ≤ x) (same : u ≡ x [ZMOD v]) :
    Hit n p q x v :=
  past.trans ⟨1, one_ne_zero, by simpa using translate n pos le same⟩

/-- The V word: k copies of B, then T and B. -/
private theorem reverseRow (n p q : ℤ) (k : ℕ) :
    let z := (1-n)*q - n*p
    ∃ x : ℤ, Run n p q x z ∧ (n-1)*x = n^k*(z+(n-1)*q) - n*z := by
  induction k generalizing p q with
  | zero =>
    refine ⟨n*(p+q), ?_, by ring⟩
    convert (Run.start (n := n) (p := p) (q := q)).shift.bend using 1
    ring
  | succ k ih =>
    obtain ⟨x, word, eq⟩ := ih (n*p) (q-n*p)
    have row : (1-n)*(q-n*p)-n*(n*p) = (1-n)*q-n*p := by ring
    refine ⟨x, Run.start.bend.trans (row ▸ word), ?_⟩
    rw [pow_succ]
    linear_combination eq

/-- The C word: B and T, then the V word. -/
private theorem forwardRow (n p q : ℤ) (k : ℕ) :
    let z := n*(n-1)*p + (1-2*n)*q
    ∃ x : ℤ, Run n p q x z ∧ (n-1)*x = -n^(k+1)*q - n*z := by
  obtain ⟨x, word, eq⟩ := reverseRow n (n*p+(q-n*p)) (q-n*p) k
  have row : (1-n)*(q-n*p) - n*(n*p+(q-n*p)) = n*(n-1)*p + (1-2*n)*q := by ring
  refine ⟨x, Run.start.bend.shift.trans (row ▸ word), ?_⟩
  rw [pow_succ]
  linear_combination eq

end

/-- Split the primes of the slope between the two stationary behaviors. -/
structure Lane where
  /-- Product of the prime powers at which the denominator stays a unit. -/
  a : ℕ
  /-- Common factor removed at each B in this profile. -/
  b : ℕ
  growth : 1 < a
  live : 0 < b
  apart : IsCoprime (a : ℤ) (b : ℤ)

namespace Lane

variable (l : Lane)

/-- Slope and determinant of the second letter. -/
def n : ℕ := l.a * l.b

/-- Lower-left entry of the C word. -/
def m : ℕ := l.n * (l.n-1)

/-- Keep the sign modulo four as well as the row congruence. -/
def level : ℕ := 4*l.m

/-- Lower-left entry of C after dividing out b. -/
def f : ℤ := l.a * ((l.n : ℤ)-1)

/-- Lower-right entry of the C word. -/
def d : ℤ := 1 - 2 * (l.n : ℤ)

theorem slope : 1 < l.n := lt_of_lt_of_le l.growth (Nat.le_mul_of_pos_right _ l.live)

theorem prod : (l.n : ℤ) = (l.a : ℤ)*l.b := by simp [n]

theorem mcast : (l.m : ℤ) = (l.n : ℤ)*((l.n : ℤ)-1) := by
  rw [m, Nat.cast_mul, Nat.cast_sub l.slope.le, Nat.cast_one]

theorem levelPos : 0 < l.level := by
  have := l.slope
  unfold level m
  exact Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))

theorem apos : 0 < (l.a : ℤ) := by
  have := l.growth
  omega

theorem bpos : 0 < (l.b : ℤ) := by
  have := l.live
  omega

theorem fpos : 0 < l.f := by
  have := l.slope
  exact mul_pos l.apos (by omega)

theorem seam : IsCoprime (l.b : ℤ) ((l.n : ℤ)-1) := by
  refine ⟨l.a, -1, ?_⟩
  rw [l.prod]
  ring

theorem oppositeSeam : IsCoprime (l.a : ℤ) ((l.n : ℤ)-1) := by
  refine ⟨l.b, -1, ?_⟩
  rw [l.prod]
  ring

variable {l} {r s : ℕ} {p : ℤ}

/-- Realize a positive-denominator crossing from a single row equation. -/
theorem forward {h : ℕ} (long : 2 ≤ h)
    (leg : (l.b : ℤ)^h * s = l.f * p + l.d * r) :
    ∃ z : ℤ, Hit l.n p ((l.b : ℤ)*r) z ((l.b : ℤ)*s) ∧
      l.f*z = -(l.n : ℤ)^2*s - (l.a : ℤ)^h*r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' long
  obtain ⟨w, walk, row⟩ := forwardRow l.n p ((l.b : ℤ)*r) k
  have bottom : (l.n : ℤ)*((l.n : ℤ)-1)*p + (1-2*(l.n : ℤ))*((l.b : ℤ)*r) =
      (l.b : ℤ)^(k+2) * (l.b*s : ℤ) := by
    have eq' : (l.b : ℤ)^(k+2)*s =
        (l.a : ℤ)*(l.a*l.b-1 : ℤ)*p + (1-2*(l.a*l.b : ℤ))*r := by
      simpa only [f, d, l.prod] using leg
    rw [l.prod]
    linear_combination -(l.b : ℤ) * eq'
  have eq : ((l.n : ℤ)-1)*w =
      (l.b : ℤ)^(k+2) * (-(l.a : ℤ)^(k+1)*r - (l.n : ℤ)*l.b*s) := by
    rw [row, bottom, l.prod, mul_pow]
    ring
  obtain ⟨z, hz⟩ := (l.seam.pow_left (m := k+2)).dvd_of_dvd_mul_left
    (show (l.b : ℤ)^(k+2) ∣ ((l.n : ℤ)-1)*w from ⟨_, eq⟩)
  have nonzero := pow_ne_zero (k+2) l.bpos.ne'
  refine ⟨z, ⟨_, nonzero, ?_⟩, ?_⟩
  · rw [← hz, ← bottom]
    exact walk
  · have reduced : ((l.n : ℤ)-1)*z =
        -(l.a : ℤ)^(k+1)*r - (l.n : ℤ)*l.b*s := by
      refine mul_left_cancel₀ nonzero ?_
      rw [mul_left_comm, ← hz, eq]
    unfold f
    rw [mul_assoc, reduced, l.prod]
    ring

/-- A negative crossing reverses orientation; the second identity
records both the new slot modulo b and the new symbol modulo s. -/
theorem reverse {h : ℕ} (long : 1 ≤ h)
    (leg : (l.b : ℤ)^h * s = (l.a : ℤ)*p + ((l.n : ℤ)-1)*r) :
    ∃ z : ℤ, Hit l.n p ((l.b : ℤ)*r) z ((l.b : ℤ)*s) ∧
      ((l.n : ℤ)-1) * (l.a*z + (l.a : ℤ)^h*r) = (l.b : ℤ) * s * (l.a * ((l.n : ℤ)^(h-1)-l.n)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' long
  obtain ⟨w, walk, row⟩ := reverseRow l.n p ((l.b : ℤ)*r) k
  have bottom : (1-(l.n : ℤ))*((l.b : ℤ)*r) - l.n*p =
      -(l.b : ℤ)^(k+1) * (l.b*s : ℤ) := by
    have eq' : (l.b : ℤ)^(k+1)*s =
        (l.a : ℤ)*p + (l.a*l.b-1 : ℤ)*r := by simpa only [l.prod] using leg
    rw [l.prod]
    linear_combination (l.b : ℤ) * eq'
  have eq : ((l.n : ℤ)-1)*w =
      -(l.b : ℤ)^(k+1) * (-(l.a : ℤ)^k*r*(l.n-1 : ℤ) + (l.b : ℤ)*s*((l.n : ℤ)^k-l.n)) := by
    rw [row, bottom, l.prod]
    simp only [mul_pow]
    ring
  have div : (l.b : ℤ)^(k+1) ∣ ((l.n : ℤ)-1)*w := by
    rw [eq]
    exact dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_refl _)) _
  obtain ⟨z, hz⟩ := (l.seam.pow_left (m := k+1)).dvd_of_dvd_mul_left div
  have nonzero := pow_ne_zero (k+1) l.bpos.ne'
  refine ⟨-z, ⟨_, neg_ne_zero.mpr nonzero, ?_⟩, ?_⟩
  · rw [neg_mul_neg, ← hz, ← bottom]
    exact walk
  · have reduced : ((l.n : ℤ)-1)*(-z) =
        -(l.a : ℤ)^k*r*(l.n-1 : ℤ) + (l.b : ℤ)*s*((l.n : ℤ)^k-l.n) := by
      refine mul_left_cancel₀ (neg_ne_zero.mpr nonzero) ?_
      rw [mul_left_comm, neg_mul_neg, ← hz, eq]
    rw [pow_succ (l.a : ℤ), Nat.add_sub_cancel]
    linear_combination (l.a : ℤ) * reduced

end Lane

end MatrixMortality.Transit
