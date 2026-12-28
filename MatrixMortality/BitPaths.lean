import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.End
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A two-step bound for paths meeting few ones

A path takes steps h or h+1 and collects bits at its destinations.
The minimum cost has a useful exponential moment because the two
orders of unlike steps share a destination.
-/

namespace MatrixMortality.BitPaths

open Finset

variable {Ω : Type*} {D : ℕ}

/-- Fair independent bits through D, expressed by the permutations
that flip individual coordinates of a finite sample space. -/
def Fair (bit : ℕ → Ω → Bool) (D : ℕ) : Prop :=
  ∀ i ≤ D, ∃ σ : Equiv.Perm Ω, ∀ j x, bit j (σ x) = if j = i then !(bit j x) else bit j x

/-- A path of cost k has weight 64⁻ᵏ. -/
def weight (b : Bool) : ℚ := if b then 1/64 else 1

/-- The largest product of weights in n steps starting at i. -/
def prize (bit : ℕ → Ω → Bool) (h : ℕ) : ℕ → ℕ → Ω → ℚ
  | 0, _, _ => 1
  | n+1, i, x =>
    max (weight (bit (i+h) x) * prize bit h n (i+h) x)
      (weight (bit (i+h+1) x) * prize bit h n (i+h+1) x)

private theorem live (b : Bool) : 0 ≤ weight b := by
  cases b <;> norm_num [weight]

private theorem coalesce (a b l m r : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : 0 ≤ l) (hm : 0 ≤ m) (hr : 0 ≤ r) :
    max (a * max l m) (b * max m r) ≤ a*l + max a b*m + b*r := by
  rw [mul_max_of_nonneg _ _ ha, mul_max_of_nonneg _ _ hb, max_mul_of_nonneg _ _ hm]
  have left := mul_nonneg ha hl
  have right := mul_nonneg hb hr
  have mid := le_max_left (a*m) (b*m)
  have alt := le_max_right (a*m) (b*m)
  have pos := le_trans (mul_nonneg ha hm) mid
  exact max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))

variable {bit : ℕ → Ω → Bool} {h : ℕ}

private theorem nonneg (n i : ℕ) (x : Ω) : 0 ≤ prize bit h n i x := by
  induction n generalizing i with
  | zero => exact zero_le_one
  | succ n ih => exact le_max_of_le_left (mul_nonneg (live _) (ih _))

private theorem beyond (pos : 0 < h) (n i : ℕ) {x y : Ω}
    (same : ∀ j > i, bit j x = bit j y) : prize bit h n i x = prize bit h n i y := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [prize, prize, same (i+h) (by omega), same (i+h+1) (by omega),
      ih (i+h) (fun j hj => same j (by omega)), ih (i+h+1) (fun j hj => same j (by omega))]

private def step (bit : ℕ → Ω → Bool) (h n i : ℕ) (x : Ω) :=
  weight (bit i x) * prize bit h n i x

variable [Fintype Ω]

private theorem average (fair : Fair bit D) {i : ℕ} (hi : i ≤ D) (f : Bool → Ω → ℚ)
    (fixed : ∀ b x y, (∀ j > i, bit j x = bit j y) → f b x = f b y) :
    (∑ x, f (bit i x) x) = ∑ x, (f false x + f true x)/2 := by
  obtain ⟨σ,flip⟩ := fair i hi
  have other := Equiv.sum_comp σ (fun x => f (bit i x) x)
  have point (x : Ω) : f (bit i (σ x)) (σ x) + f (bit i x) x =
      2*((f false x + f true x)/2) := by
    rw [fixed _ (σ x) x (fun j hj => by rw [flip, if_neg (by omega)]), flip, if_pos rfl]
    cases bit i x <;> simp only [Bool.not_true, Bool.not_false] <;> ring
  have eq := sum_congr (s₁ := univ) rfl (fun x _ => point x)
  rw [sum_add_distrib, ← mul_sum, other] at eq
  linarith

private theorem simple (fair : Fair bit D) (pos : 0 < h) (n : ℕ) {i : ℕ} (hi : i ≤ D) :
    (∑ x, step bit h n i x) = (65/128) * ∑ x, prize bit h n i x := by
  have eq := average fair hi (fun b x => weight b * prize bit h n i x)
    fun _ _ _ same => congrArg _ (beyond pos n i same)
  refine eq.trans ?_
  rw [mul_sum]
  exact sum_congr rfl fun x _ => by norm_num [weight]; ring

private theorem straight (fair : Fair bit D) (pos : 0 < h) (n : ℕ)
    {i j : ℕ} (lt : i < j) (stop : j ≤ D) :
    (∑ x, weight (bit i x) * step bit h n j x) =
      (65/128)^2 * ∑ x, prize bit h n j x := by
  have eq := average fair (lt.le.trans stop) (fun b x => weight b * step bit h n j x) (by
    intro b x y same
    rw [step, step, same j lt, beyond pos n j (fun k hk => same k (by omega))])
  refine eq.trans ?_
  rw [sq, mul_assoc, ← simple fair pos n stop, mul_sum]
  exact sum_congr rfl fun x _ => by norm_num [weight]; ring

private theorem turn (fair : Fair bit D) (pos : 0 < h) (n : ℕ)
    {i j : ℕ} (lt : i+1 < j) (stop : j ≤ D) :
    (∑ x, max (weight (bit i x)) (weight (bit (i+1) x)) * step bit h n j x) =
      (193/256)*(65/128) * ∑ x, prize bit h n j x := by
  let v (a b : Bool) := max (weight a) (weight b)
  have first := average fair (show i ≤ D by omega)
    (fun a x => v a (bit (i+1) x) * step bit h n j x) (by
      intro b x y same
      rw [step, step, same j (by omega), same (i+1) (by omega),
        beyond pos n j (fun k hk => same k (by omega))])
  have next := average fair (show i+1 ≤ D by omega)
    (fun b x => (v false b * step bit h n j x + v true b * step bit h n j x)/2) (by
      intro b x y same
      rw [step, step, same j (by omega), beyond pos n j (fun k hk => same k (by omega))])
  refine first.trans (next.trans ?_)
  rw [mul_assoc, ← simple fair pos n stop, mul_sum]
  exact sum_congr rfl fun x _ => by norm_num [v, weight, max_def]; ring

/-- The four two-step paths need only three terms. At independent
fair sites the sum of their expected weights is below nine tenths. -/
theorem decay (fair : Fair bit D) (pos : 0 < h) (n i : ℕ) (room : i+2*n*(h+1) ≤ D) :
    (∑ x, prize bit h (2*n) i x) ≤ (9/10)^n * Fintype.card Ω := by
  induction n generalizing i with
  | zero => simp [prize]
  | succ n ih =>
    let a := i+h
    let b := i+h+1
    let j := i+2*h
    have endRoom : j+2+2*n*(h+1) ≤ D := by
      have eq : i+2*(n+1)*(h+1) = j+2+2*n*(h+1) := by dsimp [j]; ring
      exact eq ▸ room
    have point (x : Ω) : prize bit h (2*(n+1)) i x ≤
        weight (bit a x) * step bit h (2*n) j x +
        max (weight (bit a x)) (weight (bit b x)) * step bit h (2*n) (j+1) x +
        weight (bit b x) * step bit h (2*n) (j+2) x := by
      have positive (k : ℕ) : 0 ≤ step bit h (2*n) k x := mul_nonneg (live _) (nonneg _ _ _)
      rw [Nat.mul_succ, prize, prize, prize, show i+h+h = j by dsimp [j]; omega,
        show i+h+1+h = j+1 by dsimp [j]; omega]
      exact coalesce _ _ _ _ _ (live _) (live _) (positive j) (positive (j+1)) (positive (j+2))
    refine (sum_le_sum fun x _ => point x).trans ?_
    rw [sum_add_distrib, sum_add_distrib, straight fair pos _ (show a < j by dsimp [a,j]; omega)
      (by omega), turn fair pos _ (show a+1 < j+1 by dsimp [a,j]; omega) (by omega),
      straight fair pos _ (show b < j+2 by dsimp [b,j]; omega) (by omega)]
    rw [pow_succ (9/10:ℚ)]
    have rest : 0 ≤ (9/10:ℚ)^n * Fintype.card Ω := by positivity
    linarith only [rest, ih j (by omega), ih (j+1) (by omega), ih (j+2) endRoom]

end MatrixMortality.BitPaths
