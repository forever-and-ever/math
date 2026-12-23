import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Tripling and adding one with negative halving

Read a proposed walk backwards: multiply by −2 or subtract one and
divide exactly by three. A certificate splits the input progression
by base-three digits. Each leaf gives a word reducing absolute value
by a uniform factor on its entire progression, except at the root 1.
-/

namespace MatrixMortality.NegativeHalf

/-- Counted walks on integers, with no division of an odd number. -/
inductive Walk (s : ℤ) : ℕ → ℤ → Prop
  | start : Walk s 0 s
  | grow {n x} : Walk s n x → Walk s (n+1) (3*x+1)
  | half {n x} : Walk s n (-2*x) → Walk s (n+1) x

variable {s x y r d p q t : ℤ} {n : ℕ}

theorem Walk.residue (path : Walk 1 n x) : x%3 = 1 := by
  induction path with
  | start => decide
  | grow => omega
  | half _ ih => omega

private theorem halves (k : ℕ) (path : Walk s n ((-2)^k*x)) : Walk s (n+k) x := by
  induction k generalizing x with
  | zero => simpa using path
  | succ k ih =>
    rw [pow_succ, mul_assoc] at path
    exact (ih path).half

/-- One block of directed moves, witnessed uniformly for every starting point. -/
def Block (y x : ℤ) (k : ℕ) : Prop :=
  ∀ {s : ℤ} {n : ℕ}, Walk s n y → Walk s (n+k) x

private def bound (p r : ℤ) : Prop := -99*r ≤ 100*p ∧ 100*p ≤ 99*r

private instance (p r : ℤ) : Decidable (bound p r) := by unfold bound; infer_instance

private theorem ray (hp : bound p r) (hq : bound q d) (ht : 0 ≤ t) :
    bound (p+q*t) (r+d*t) := by
  constructor
  · linarith only [hp.1, mul_le_mul_of_nonneg_right hq.1 ht]
  · linarith only [hp.2, mul_le_mul_of_nonneg_right hq.2 ht]

private theorem shrink (slope : bound q d) (centre : r = 1 ∨ bound p r)
    (left : bound (p-q) (d-r)) (right : bound (p+q) (r+d)) (avoid : r+d*t ≠ 1) :
    100*(p+q*t).natAbs ≤ 99*(r+d*t).natAbs := by
  rcases lt_trichotomy t 0 with neg | zero | pos
  · have rev : bound (-q) d := by unfold bound at slope ⊢; omega
    have low := ray left rev (show 0 ≤ -t-1 by omega)
    rw [show p-q+-q*(-t-1) = p+q*t by ring, show d-r+d*(-t-1) = -(r+d*t) by ring] at low
    unfold bound at low
    omega
  · subst t
    simp only [mul_zero, add_zero] at avoid ⊢
    have mid := centre.resolve_left avoid
    unfold bound at mid
    omega
  · have high := ray right slope (show 0 ≤ t-1 by omega)
    rw [show p+q+q*(t-1) = p+q*t by ring, show r+d+d*(t-1) = r+d*t by ring] at high
    unfold bound at high
    omega

/-- Each entry k reads k negative doublings and then one exact division
in reverse. The initial affine form is r+d*t; the current one is p+q*t. -/
def check (r d p q : ℤ) : List ℕ → Bool
  | [] => decide (p%3 = 1 ∧ q%3 = 0 ∧ bound q d ∧ (r = 1 ∨ bound p r) ∧
      bound (p-q) (d-r) ∧ bound (p+q) (r+d))
  | k :: ks =>
    let a := (-2)^k*p-1
    let b := (-2)^k*q
    decide (a%3 = 0 ∧ b%3 = 0) && check r d (a/3) (b/3) ks

private def cost : List ℕ → ℕ
  | [] => 0
  | k :: ks => cost ks + 1 + k

private theorem sound {ks : List ℕ} (ok : check r d p q ks) (avoid : r+d*t ≠ 1) :
    ∃ y, y%3 = 1 ∧ 100*y.natAbs ≤ 99*(r+d*t).natAbs ∧ Block y (p+q*t) (cost ks) := by
  induction ks generalizing p q with
  | nil =>
    rw [check, decide_eq_true_eq] at ok
    obtain ⟨unit, step, slope, centre, left, right⟩ := ok
    refine ⟨p+q*t, ?_, shrink slope centre left right avoid, fun h => h⟩
    rw [Int.add_emod, unit, Int.mul_emod, step]
    simp
  | cons k ks ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨ha, hb⟩, tail⟩ := ok
    obtain ⟨z, unit, small, block⟩ := ih tail
    refine ⟨z, unit, small, ?_⟩
    intro u m path
    have lift := (block path).grow
    have a := Int.mul_ediv_cancel' (Int.dvd_iff_emod_eq_zero.mpr ha)
    have b := Int.mul_ediv_cancel' (Int.dvd_iff_emod_eq_zero.mpr hb)
    rw [mul_add, ← mul_assoc (3:ℤ) _ t, a, b,
      show (-2)^k*p-1+(-2)^k*q*t+1 = (-2)^k*(p+q*t) by ring] at lift
    simpa only [cost, Nat.add_assoc] using halves k lift

/-- Split t by its next ternary digit, or stop with a list of gaps. -/
inductive Plan
  | leaf (gaps : List ℕ)
  | fork (zero one two : Plan)

/-- A finite proof of descent for the progression r+d*t. -/
def Plan.valid (r d : ℤ) : Plan → Bool
  | .leaf gaps => decide (cost gaps ≤ 49) && check r d r d gaps
  | .fork a b c => a.valid r (3*d) && b.valid (r+d) (3*d) && c.valid (r+2*d) (3*d)

/-- The certified reduction costs at most 49 steps. -/
def Drops (x : ℤ) : Prop :=
  ∃ y, y%3 = 1 ∧ 100*y.natAbs ≤ 99*x.natAbs ∧ ∃ k ≤ 49, Block y x k

theorem Plan.sound {a : Plan} (ok : a.valid r d) (avoid : r+d*t ≠ 1) :
    Drops (r+d*t) := by
  induction a generalizing r d t with
  | leaf gaps =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨z, unit, small, block⟩ := NegativeHalf.sound ok.2 avoid
    exact ⟨z, unit, small, _, ok.1, block⟩
  | fork a b c ia ib ic =>
    simp only [valid, Bool.and_eq_true] at ok
    rcases (show t%3 = 0 ∨ t%3 = 1 ∨ t%3 = 2 by omega) with lo | mid | hi
    · rw [show r+d*t = r+3*d*(t/3) by
        have digit : t = 3*(t/3) := by omega
        linear_combination d * digit] at avoid ⊢
      exact ia ok.1.1 avoid
    · rw [show r+d*t = r+d+3*d*(t/3) by
        have digit : t = 1+3*(t/3) := by omega
        linear_combination d * digit] at avoid ⊢
      exact ib ok.1.2 avoid
    · rw [show r+d*t = r+2*d+3*d*(t/3) by
        have digit : t = 2+3*(t/3) := by omega
        linear_combination d * digit] at avoid ⊢
      exact ic ok.2 avoid

end MatrixMortality.NegativeHalf
