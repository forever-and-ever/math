import MatrixMortality.PrimeWidth
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The two separated readings at a prime

Use coordinates in which the attracting lines are zero and one,
and the repelling lines are infinity and r. The two forward images
of the unit ball are disjoint when r is outside that ball. Except
for the choice of when to enter, this bounds the multiplicity of
incidence witnesses.
-/

namespace MatrixMortality.PrimeWidth

variable {K : Type*} [Field K]

private def num (v r x : K) := x-r+v*r*(1-x)

private def den (v r x : K) := x-r+v*(1-x)

/-- The two projectivities in the chart. None is the point at infinity. -/
def letter [DecidableEq K] (u v r : K) : Bool → Option K → Option K
  | false, x => x.map (u * ·)
  | true, none => some ((1-v*r)/(1-v))
  | true, some x => if den v r x = 0 then none else some (num v r x/den v r x)

/-- The escape depth d+1 measures the distance from the second repeller
to the unit ball in steps of contraction by a factor of P. -/
structure Separated (N : AbsoluteValue K ℚ) (u v r : K) (P : ℚ) (d : ℕ) : Prop where
  ultra : IsNonarchimedean N
  base : 1 < P
  depth : N r = P^(d+1)
  first : N u * P ≤ 1
  second : N v * P ≤ 1
  live : u ≠ 0 ∧ v ≠ 0

namespace Separated

variable {N : AbsoluteValue K ℚ} {u v r x : K} {P : ℚ} {d : ℕ}
  (s : Separated N u v r P d)

include s

private theorem far : 1 < N r := by
  rw [s.depth, pow_succ]
  exact s.base.trans_le (le_mul_of_one_le_left (by linarith [s.base]) (one_le_pow₀ s.base.le))

private theorem small {t : K} (ht : N t * P ≤ 1) : N t < 1 := by
  by_contra! big
  exact s.base.not_ge ((le_mul_of_one_le_left (by linarith [s.base]) big).trans ht)

private theorem tight {t x : K} {k : ℕ} (ht : N t * P ≤ 1) (hx : N x ≤ P^(k+1)) :
    N t * N x ≤ P^k := by
  calc
    N t * N x ≤ N t * P^(k+1) := mul_le_mul_of_nonneg_left hx (N.nonneg t)
    _ = N t * P * P^k := by rw [pow_succ', ← mul_assoc]
    _ ≤ P^k := mul_le_of_le_one_left (by linarith [one_le_pow₀ (n := k) s.base.le]) ht

private theorem gap {x : K} (hx : N x < N r) : N (x-r) = N r := by
  have h : N x < N (-r) := by rwa [N.map_neg]
  rw [sub_eq_add_neg, s.ultra.add_eq_right_of_lt h, N.map_neg]

private theorem span (x : K) : N (1-x) ≤ max 1 (N x) := by
  rw [sub_eq_add_neg]
  exact (s.ultra _ _).trans (by rw [N.map_neg, N.map_one])

private theorem bottom (hx : N x < N r) : N (den v r x) = N r := by
  have h : N (v*(1-x)) < N (x-r) := by
    rw [N.map_mul, s.gap hx]
    exact (mul_le_of_le_one_left (N.nonneg _) (s.small s.second).le).trans_lt
      ((s.span x).trans_lt (max_lt s.far hx))
  rw [den, s.ultra.add_eq_left_of_lt h, s.gap hx]

private theorem safe (hx : N x < N r) : den v r x ≠ 0 := by
  intro zero
  have low := s.far
  rw [← s.bottom hx, zero, N.map_zero] at low
  exact (by decide : ¬(1:ℚ) < 0) low

private theorem cost {t : ℚ} (hx : N x < N r) (one : 1 ≤ t) (bound : N v * N x ≤ t) :
    N (num v r x/den v r x) ≤ t := by
  have pos : 0 < N r := lt_trans (by decide) s.far
  have h : N v * N (1-x) ≤ t := by
    refine (mul_le_mul_of_nonneg_left (s.span x) (N.nonneg v)).trans ?_
    rcases le_total 1 (N x) with lo | hi
    · rw [max_eq_right lo]
      exact bound
    · rw [max_eq_left hi, mul_one]
      exact (s.small s.second).le.trans one
  rw [map_div₀, s.bottom hx, div_le_iff₀ pos]
  refine (s.ultra _ _).trans (max_le ?_ ?_)
  · rw [s.gap hx]
    exact le_mul_of_one_le_left pos.le one
  · rw [N.map_mul, N.map_mul, mul_right_comm]
    exact mul_le_mul_of_nonneg_right h pos.le

private theorem full (hx : N x ≤ 1) : N (num v r x/den v r x) = 1 := by
  have gap := hx.trans_lt s.far
  have low : N (v*r*(1-x)) < N (x-r) := by
    rw [N.map_mul, N.map_mul, s.gap gap]
    have h : N (1-x) ≤ 1 := (s.span x).trans (max_le le_rfl hx)
    exact (mul_le_of_le_one_right (N.nonneg _ |>.trans_eq (N.map_mul v r)) h).trans_lt
      (mul_lt_of_lt_one_left (lt_trans (by decide) s.far) (s.small s.second))
  rw [map_div₀, num, s.ultra.add_eq_left_of_lt low, s.gap gap, s.bottom gap]
  exact div_self (lt_trans (by decide) s.far).ne'

private theorem outside (hx : N r < N x) :
    N (num v r x/den v r x) ≤ P^d ∧ den v r x ≠ 0 := by
  have big := s.far.trans hx
  have pos : 0 < N x := lt_trans (by decide) big
  have h₁ : N (1-x) ≤ N x := (s.span x).trans (max_le big.le le_rfl)
  have h₂ : N (x-r) = N x := by
    have low : N (-r) < N x := by rwa [N.map_neg]
    rw [sub_eq_add_neg, s.ultra.add_eq_left_of_lt low]
  have h : N (den v r x) = N x := by
    have low : N (v*(1-x)) < N (x-r) := by
      rw [N.map_mul, h₂]
      exact (mul_le_mul_of_nonneg_left h₁ (N.nonneg v)).trans_lt
        (mul_lt_of_lt_one_left pos (s.small s.second))
    rw [den, s.ultra.add_eq_left_of_lt low, h₂]
  constructor
  · rw [map_div₀, h, div_le_iff₀ pos]
    refine (s.ultra _ _).trans (max_le ?_ ?_)
    · rw [h₂]
      exact le_mul_of_one_le_left pos.le (one_le_pow₀ s.base.le)
    · rw [N.map_mul, N.map_mul]
      exact mul_le_mul (s.tight s.second s.depth.le) h₁ (N.nonneg _)
        (pow_nonneg (by linarith [s.base]) _)
  · intro zero
    rw [zero, N.map_zero] at h
    exact pos.ne h

private theorem pole : N ((1-v*r)/(1-v)) ≤ P^d := by
  have small : N (-v) < N 1 := by rw [N.map_neg, N.map_one]; exact s.small s.second
  rw [map_div₀, sub_eq_add_neg 1 v, s.ultra.add_eq_left_of_lt small, N.map_one, div_one]
  rw [sub_eq_add_neg]
  refine (s.ultra _ _).trans (max_le ?_ ?_)
  · rw [N.map_one]
    exact one_le_pow₀ s.base.le
  · rw [N.map_neg, N.map_mul]
    exact s.tight s.second s.depth.le

private theorem before (k : ℕ) (h : k ≤ d) : P^k < N r := by
  rw [s.depth]
  exact pow_lt_pow_right₀ s.base (Nat.lt_succ_of_le h)

variable [DecidableEq K]

private theorem shrink {i k : ℕ} (h : i ≤ k+1)
    (start : N x ≤ P^(min i d)) (b : Bool) :
    ∃ y, letter u v r b (some x) = some y ∧ N y ≤ P^(min k d) := by
  have le : min i d ≤ min k d + 1 := by omega
  have hx := start.trans (pow_le_pow_right₀ s.base.le le)
  have low := start.trans_lt (s.before _ (min_le_right _ _))
  cases b with
  | false =>
    refine ⟨u*x, rfl, ?_⟩
    rw [N.map_mul]
    exact s.tight s.first hx
  | true =>
    refine ⟨num v r x/den v r x, if_neg (s.safe low), ?_⟩
    exact s.cost low (one_le_pow₀ s.base.le) (s.tight s.second hx)

private theorem read (hx : N x ≤ 1) {z : K} (hz : N z ≤ 1)
    {i j : Bool} (eq : letter u v r i (some x) = letter u v r j (some z)) :
    i = j ∧ some x = some z := by
  have first (a : K) (ha : N a ≤ 1) : N (u*a) < 1 := by
    rw [N.map_mul]
    exact (mul_le_of_le_one_right (N.nonneg u) ha).trans_lt (s.small s.first)
  have sep (a c : K) (ha : N a ≤ 1) (hc : N c ≤ 1)
      (same : u*a = num v r c / den v r c) : False := by
    have hi := s.full hc
    rw [← same] at hi
    exact (first a ha).ne hi
  have px := s.safe (hx.trans_lt s.far)
  have pz := s.safe (hz.trans_lt s.far)
  have rn : r ≠ 1 := fun eq => s.far.ne (by rw [eq, N.map_one])
  cases i <;> cases j <;> simp only [letter, Option.map_some, if_neg px, if_neg pz,
    Option.some.injEq] at eq
  · exact ⟨rfl, congrArg some (mul_left_cancel₀ s.live.1 eq)⟩
  · exact (sep x z hx hz eq).elim
  · exact (sep z x hz hx eq.symm).elim
  · have zero : v * (r-1)^2 * (x-z) = 0 := by
      have cross := (div_eq_div_iff px pz).mp eq
      unfold num den at cross
      linear_combination cross
    have nz := mul_ne_zero s.live.2 (pow_ne_zero 2 (sub_ne_zero.mpr rn))
    exact ⟨rfl, congrArg some (sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left nz))⟩

/-- The bounded delay before the two images separate. -/
def delay (s : Separated N u v r P d) : Delay (letter u v r) d where
  within k t := ∃ x, t = some x ∧ N x ≤ P^(min k d)
  split t := by
    cases t with
    | none => exact .inr ⟨_, rfl, by simpa using s.pole⟩
    | some x =>
      rcases le_or_gt (N x) (N r) with le | lt
      · refine .inl ⟨u*x, rfl, ?_⟩
        rw [min_self, N.map_mul]
        exact s.tight s.first (le.trans s.depth.le)
      · obtain ⟨bound, nz⟩ := s.outside lt
        exact .inr ⟨_, if_neg nz, by simpa using bound⟩
  spend := by
    rintro k _ ⟨x, rfl, hx⟩ b
    exact s.shrink le_rfl hx b
  closed := by
    rintro _ ⟨x, rfl, hx⟩ b
    exact s.shrink (by decide : 0 ≤ 0+1) hx b
  read := by
    rintro i j _ _ ⟨x, rfl, hx⟩ ⟨z, rfl, hz⟩ eq
    exact s.read (by simpa using hx) (by simpa using hz) eq

/-- The bound includes every starting line, the poles and infinity. -/
theorem linear (x y : Option K) (n : ℕ) :
    (hits (letter u v r) y n x).card ≤ 1+n*2^d :=
  s.delay.linear

end Separated
end MatrixMortality.PrimeWidth
