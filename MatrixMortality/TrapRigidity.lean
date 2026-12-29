import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Digital traps for shortcut maps

A collision of two digit blocks forces a period of every harmonic table
of conditional densities. Two transfers give finite kernels up to an
observation, such as equality off a set of density zero.

Astra 6.3, elicited by @eternalism_4eva.
-/

namespace MatrixMortality.TrapRigidity

open Finset

section Harmonic

variable {S G D : Type*} [Fintype S] [Fintype G] [AddCommGroup G] [Fintype D]

/-- The next state uses the digit block; the residue also receives a translation. -/
def Balanced (step : S → D → S) (shift : D → G) (h : S → G → ℝ) : Prop :=
  ∀ s x, ∑ i, h (step s i) (x + shift i) = ∑ _ : D, h s x

private theorem collision_le (step : S → D → S) (shift : D → G) (h : S → G → ℝ)
    (law : Balanced step shift h) (u v : D) (same : ∀ s, step s u = step s v)
    (s : S) (x : G) : h s (x + shift u) ≤ h s (x + shift v) := by
  classical
  let diff (p : S × G) := h p.1 (p.2 + shift u) - h p.1 (p.2 + shift v)
  let value (p : S × G) := h p.1 (p.2 + shift v)
  obtain ⟨p, _, largest⟩ := exists_max_image univ diff ⟨(s,x), mem_univ _⟩
  let top := univ.filter fun z => diff z = diff p
  have first : p ∈ top := mem_filter.mpr ⟨mem_univ _, rfl⟩
  obtain ⟨q, hq, best⟩ := exists_max_image top value ⟨p, first⟩
  let child (i : D) := (step q.1 i, q.2 + shift i)
  have mean (i : D) :
      ∑ j, h (child j).1 ((child j).2 + shift i) = ∑ _ : D, h q.1 (q.2 + shift i) := by
    simp only [child, add_right_comm q.2 _ (shift i)]
    exact law q.1 (q.2 + shift i)
  have peak : diff q = diff p := (mem_filter.mp hq).2
  have fixed (i : D) : child i ∈ top := by
    have upper : ∀ j ∈ univ, diff (child j) ≤ diff p := fun _ _ => largest _ (mem_univ _)
    have avg : ∑ j, diff (child j) = ∑ _ : D, diff p := by
      rw [← peak]
      unfold diff
      rw [sum_sub_distrib, mean u, mean v, sum_sub_distrib]
    exact mem_filter.mpr ⟨mem_univ _, (sum_eq_sum_iff_of_le upper).mp avg i (mem_univ _)⟩
  have equal (i : D) : value (child i) = value q := by
    have upper : ∀ j ∈ univ, value (child j) ≤ value q := fun j _ => best _ (fixed j)
    exact (sum_eq_sum_iff_of_le upper).mp (mean v) i (mem_univ _)
  have tie : diff (child v) = 0 := by
    have eq := (equal u).trans (equal v).symm
    dsimp [child, value] at eq
    rw [same, add_right_comm q.2] at eq
    exact sub_eq_zero.mpr eq
  have zero : diff p = 0 := ((mem_filter.mp (fixed v)).2).symm.trans tie
  exact sub_nonpos.mp ((largest (s,x) (mem_univ _)).trans_eq zero)

/-- Equal actions on the states make the two shifts interchangeable. -/
theorem collision (step : S → D → S) (shift : D → G) (h : S → G → ℝ)
    (law : Balanced step shift h) (u v : D) (same : ∀ s, step s u = step s v)
    (s : S) (x : G) : h s (x + shift u) = h s (x + shift v) :=
  le_antisymm (collision_le step shift h law u v same s x)
    (collision_le step shift h law v u (fun t => (same t).symm) s x)

end Harmonic

private theorem tangent (a : ℤ) (k : ℕ) :
    ∃ t : ℤ, (1+a)^k = 1 + a * (k + a*t) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t + k + a*t, ?_⟩
    rw [pow_succ, ht]
    push_cast
    ring

private theorem stride (a m w : ℤ) (n : ℕ) (ha : a = m^2 * w) (hm : m = n)
    (j : ℕ) : ∃ z : ℤ, (1+a)^(n^j) = 1 + a*m^j*(1+m*z) := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨t,ht⟩ := tangent (a*m^j*(1+m*z)) n
    refine ⟨z + w*m^j*(1+m*z)^2*t, ?_⟩
    rw [pow_succ, pow_mul, hz, ht, ← hm, ha]
    ring

/-- At a composite odd multiplier m take any s with 2ˢ ≡ 1 modulo m².
Powers of 2ˢ fill the whole progression of one, at every depth above
the *actual* difference 2ˢ−1. No primitive root hypothesis is needed. -/
theorem wait (m s : ℕ) (hm : 0 < m) (period : (m : ℤ)^2 ∣ 2^s - 1)
    (x : ℤ) (j : ℕ) :
    ∃ k : ℕ, ((2 : ℤ)^s - 1) * m^j ∣ 2^(s*k) - (1 + (2^s-1)*x) := by
  let a : ℤ := 2^s - 1
  obtain ⟨w, hw⟩ := period
  have ha : a = (m : ℤ)^2 * w := hw
  suffices ∃ k : ℕ, ∃ z : ℤ, (1+a)^k = 1 + a*x + a*m^j*z by
    obtain ⟨k,z,hz⟩ := this
    refine ⟨k,z,?_⟩
    change (2:ℤ)^(s*k) - (1+a*x) = a*m^j*z
    have initial : (2:ℤ)^s = 1+a := by unfold a; ring
    rw [pow_mul, initial, hz]
    ring
  induction j with
  | zero => exact ⟨0,-x,by ring⟩
  | succ j ih =>
    obtain ⟨k,z,hz⟩ := ih
    obtain ⟨d,hd⟩ := stride a m w m ha rfl j
    let r := (-z % m).toNat
    have pos : 0 < (m : ℤ) := by exact_mod_cast hm
    have digit : z + r = (m : ℤ) * -(-z / m) := by
      unfold r
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne')]
      linear_combination Int.emod_add_mul_ediv (-z) (m : ℤ)
    obtain ⟨t,ht⟩ := tangent (a*m^j*(1+m*d)) r
    let u := d*r + m*w*m^j*(1+m*d)^2*t
    have jump : (1+a)^(m^j*r) = 1 + a*m^j*(r+m*u) := by
      rw [pow_mul, hd, ht, ha]
      unfold u
      ring
    refine ⟨k + m^j*r, -(-z / m) + u + m*w*(x+m^j*z)*(r+m*u), ?_⟩
    rw [pow_add, hz, jump, ha]
    linear_combination (m : ℤ)^2*w*m^j * digit

/-- Radix sections, extended to integer arguments so a carry can have either sign. -/
def sections (f : ℤ → Bool) (b : ℕ) : Set (ℤ → Bool) :=
  { g | ∃ k r : ℕ, r < b^k ∧ g = fun n => f ((b : ℤ)^k * n + r) }

variable {A : Type*}

/-- A complete list of possible carries modulo a power of two transfers a
finite radix kernel to a finite binary kernel after taking observations. -/
theorem carry (f g : ℤ → Bool) (b : ℕ) (tag : (ℤ → Bool) → A)
    (hb : 0 < b) (finite : (sections f b).Finite)
    (halve : ∀ (k : ℕ) (u v : ℤ), 0 < u →
      tag (fun n => f (2^k * (u*n + v))) = tag (fun n => f (u*n + v)))
    (digits : ∀ k t : ℕ, t < 2^k → ∃ i r j s : ℕ, r < b^i ∧ s < 2^j ∧
      (∀ n : ℤ, g (2^k * n + t) = f ((b : ℤ)^i * (2^j * n + s) + r)) ∧
      2^j ∣ b^i * s + r) :
    (tag '' sections g 2).Finite := by
  refine (finite.image tag).subset ?_
  rintro _ ⟨_, ⟨k,t,ht,rfl⟩, rfl⟩
  obtain ⟨i,r,j,s,hr,hs,read,a,ha⟩ := digits k t ht
  have hn : 0 < 2^j := Nat.one_le_pow j 2 (by decide)
  have small : a < b^i := by
    have h := Nat.mul_le_mul_left (b^i) hs
    rw [Nat.mul_succ, Nat.mul_comm (b^i) (2^j)] at h
    exact (Nat.mul_lt_mul_left hn).mp (by omega)
  have eq : (b : ℤ)^i * s + r = 2^j * a := by exact_mod_cast ha
  refine ⟨_, ⟨i,a,small,rfl⟩, ?_⟩
  rw [← halve j ((b : ℤ)^i) a (pow_pos (by exact_mod_cast hb) i)]
  refine congrArg tag (funext fun n => ?_)
  push_cast
  rw [read]
  exact congrArg f (by linear_combination -eq)

/-- Read an address in base m by a parity word. The last free digits are
the quotient of the desired address minus the word's offset, divided
by its slope numerator. A uniform bound on the offset suffices. -/
theorem address (f : ℤ → Bool) {m : ℕ} (hm : 0 < m) (L M a B : ℤ)
    (hL : 0 < L) (ha : 0 ≤ a) (small : a < L * M) (tag : (ℤ → Bool) → A)
    (finite : (sections f 2).Finite)
    (read : ∀ j s : ℕ, s < m^j →
      let p := L * (m : ℤ)^j
      let y := L * M * s + a
      ∃ c : ℤ, 0 ≤ c ∧ c ≤ B * p ∧ p ∣ y - c ∧
        ∀ z : ℤ, y - c = p * z → ∃ g ∈ sections f 2,
          tag (fun n => f (p * (M*n + z) + c)) = tag (fun n => g (M*n + z))) :
    (tag '' sections (fun n => f (L * M * n + a)) m).Finite := by
  let pack (pair : (ℤ → Bool) × ℤ) := tag (fun n => pair.1 (M*n + pair.2))
  refine ((finite.prod (Set.finite_Icc (-B) M)).image pack).subset ?_
  rintro _ ⟨_, ⟨j,s,hs,rfl⟩, rfl⟩
  let p := L * (m : ℤ)^j
  let y := L * M * s + a
  have positive : 0 < p := mul_pos hL (pow_pos (by exact_mod_cast hm) j)
  have bounds : 0 ≤ y ∧ y < p * M := by
    have slope := ha.trans_lt small
    have digit : (s : ℤ) + 1 ≤ (m : ℤ)^j := by exact_mod_cast hs
    refine ⟨add_nonneg (mul_nonneg slope.le (Int.natCast_nonneg s)) ha, ?_⟩
    calc
      y < L * M * s + L * M := add_lt_add_right small _
      _ = L * M * (s + 1) := by ring
      _ ≤ L * M * (m : ℤ)^j := mul_le_mul_of_nonneg_left digit slope.le
      _ = p * M := by
        unfold p
        ring
  obtain ⟨c,lo,hi,⟨z,hz⟩,transfer⟩ := read j s hs
  obtain ⟨g,hg,matchTag⟩ := transfer z hz
  have hz' : y - c = p * z := hz
  have rangeZ : z ∈ Set.Icc (-B) M := by
    change c ≤ B * p at hi
    constructor
    · refine (mul_le_mul_iff_right₀ positive).mp ?_
      rw [← hz', mul_neg, mul_comm p B]
      exact neg_le_sub_iff_le_add.mpr (le_add_of_nonneg_of_le bounds.1 hi)
    · refine (mul_le_mul_iff_right₀ positive).mp ?_
      rw [← hz']
      exact (sub_le_self _ lo).trans bounds.2.le
  refine ⟨(g,z), ⟨hg,rangeZ⟩, matchTag.symm.trans ?_⟩
  refine congrArg tag (funext fun n => congrArg f ?_)
  unfold p y at hz'
  linear_combination -hz'

end MatrixMortality.TrapRigidity
