import Planar.Street
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Nth

/-!
# Congruences for the calibration path

The first column after the axis fixes the absolute slot modulo a large
factor. We keep the valuations of 2, 3 and 5 in that factor exact, so
one further digit of each prime can test the program counter.
-/

namespace Planar.Street
open Mortality Sieve

/-- An existential interface keeps the kernel from evaluating this product. -/
private theorem wheel_exists : ∃ w : Nat, Nat.Coprime w 30 ∧
    ∀ d ≤ ramp, Nat.Coprime d 30 → d ∣ w := by
  let s := (Finset.range (ramp+1)).filter (fun d => Nat.Coprime d 30)
  refine ⟨∏ d ∈ s, d, Nat.coprime_prod_left_iff.mpr (fun _ h => (Finset.mem_filter.mp h).2),?_⟩
  intro d bound unit
  exact Finset.dvd_prod_of_mem (fun i => i)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),unit⟩)

/-- A common multiple of all small factors prime to thirty. -/
noncomputable def wheel := Classical.choose wheel_exists

theorem wheel_unit : Nat.Coprime wheel 30 := (Classical.choose_spec wheel_exists).1

theorem wheel_pos : 0 < wheel := by
  have := wheel_unit
  by_contra! le
  rw [Nat.eq_zero_of_le_zero le] at this
  exact (by decide : ¬Nat.Coprime 0 30) this

/-- The first lock has small-prime part exactly 8 · 9 · 5. -/
noncomputable def anchor := 360*wheel

theorem anchor_pos : 0 < anchor := Nat.mul_pos (by decide) wheel_pos

private theorem strip {u : Nat} (pos : 0<u) (bound : u≤ramp)
    (h8 : ¬8 ∣ u) (h9 : ¬9 ∣ u) (h5 : ¬5 ∣ u) : u ∣ anchor := by
  let g := Nat.gcd u 12
  obtain ⟨z,hz⟩ := (show g ∣ u from Nat.gcd_dvd_left u 12)
  have times {p q : Nat} (a : p ∣ g) (b : q ∣ z) : p*q ∣ u := by
    rw [hz]; exact Nat.mul_dvd_mul a b
  have h2 : ¬2 ∣ z := by
    intro bad
    have d2 : 2 ∣ u := dvd_trans bad (by rw [hz]; exact dvd_mul_left _ _)
    have d4 : 4 ∣ u := times (Nat.dvd_gcd d2 (by decide)) bad
    exact h8 (times (Nat.dvd_gcd d4 (by decide)) bad)
  have h3 : ¬3 ∣ z := by
    intro bad
    have d3 : 3 ∣ u := dvd_trans bad (by rw [hz]; exact dvd_mul_left _ _)
    exact h9 (times (Nat.dvd_gcd d3 (by decide)) bad)
  have five : ¬5 ∣ z := fun bad => h5 (dvd_trans bad (by rw [hz]; exact dvd_mul_left _ _))
  have ok : Nat.Coprime z 30 := by
    exact ((Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm.mul_right
      (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm).mul_right
      ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr five).symm
  have small : z≤ramp := le_trans (Nat.le_of_dvd pos (by rw [hz]; exact dvd_mul_left _ _)) bound
  have factor : z ∣ wheel := (Classical.choose_spec wheel_exists).2 _ small ok
  have d : g ∣ 360 := (Nat.gcd_dvd_right u 12).trans (by decide)
  exact hz.symm ▸ Nat.mul_dvd_mul d factor

/-- A jump into the middle of the ramp would have to shorten an
integer smaller than the lock that divides it. -/
theorem anchor_block (r : Ratio) {u : Nat} (big : 3*launch<u) (bound : u≤ramp)
    (hit : Nat.gcd anchor u ∣ r.num*launch) : False := by
  have avoid (d : Nat) (div : d ∣ 360) (miss : ¬d ∣ r.num*launch) : ¬d ∣ u :=
    fun h => miss ((Nat.dvd_gcd (div.trans (dvd_mul_right _ _)) h).trans hit)
  have d := strip (by omega : 0<u) bound
    (avoid 8 (by decide) (by cases r <;> decide))
    (avoid 9 (by decide) (by cases r <;> decide))
    (avoid 5 (by decide) (by cases r <;> decide))
  have small := Nat.le_of_dvd (by cases r <;> decide : 0 < r.num*launch)
    ((Nat.dvd_gcd d (dvd_refl u)).trans hit)
  cases r <;> norm_num [Ratio.num,launch] at small big <;> omega

namespace Locks

/-- More than the largest cleared column or slot expression. -/
abbrev limit : Nat := 100*ramp

/-- Pairwise distinct primes, all larger than the initial lock. -/
noncomputable def pin (i : Nat) := Nat.nth Nat.Prime (30*anchor+limit+i+1)

theorem prime (i : Nat) : Nat.Prime (pin i) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOf_prime _

theorem large (i : Nat) : 30*anchor+limit < pin i := by
  have h := (Nat.nth_strictMono Nat.infinite_setOf_prime).id_le (30*anchor+limit+i+1)
  exact lt_of_lt_of_le (show 30*anchor+limit<30*anchor+limit+i+1 by omega) h

theorem disjoint {i j : Nat} (ne : i ≠ j) : Nat.Coprime (pin i) (pin j) := by
  refine (Nat.coprime_primes (prime _) (prime _)).mpr fun h => ne ?_
  have eq := (Nat.nth_strictMono Nat.infinite_setOf_prime).injective h
  omega

theorem fresh (i : Nat) : Nat.Coprime (pin i) (30*anchor) := by
  have ok := anchor_pos
  exact (prime i).coprime_iff_not_dvd.mpr fun h =>
    (not_lt_of_ge (Nat.le_of_dvd (Nat.mul_pos (by decide) ok) h))
      (lt_of_le_of_lt (Nat.le_add_right _ _) (large i))

theorem collect {s : Finset Nat} {n : Nat} (h : ∀ i ∈ s, pin i ∣ n) :
    (∏ i ∈ s, pin i) ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s out ih =>
    have co : Nat.Coprime (pin i) (∏ j ∈ s, pin j) :=
      Nat.coprime_prod_right_iff.mpr fun j hj => disjoint (by rintro rfl; contradiction)
    rw [Finset.prod_insert out]
    exact co.mul_dvd_of_dvd_of_dvd (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- An arbitrarily large simultaneous solution, with one extra residue
modulo the initial lock times thirty. -/
theorem realize (s : Finset Nat) (values : Nat → Nat) (initial lower : Nat) :
    ∃ n > lower, n ≡ initial [MOD 30*anchor] ∧ ∀ i ∈ s, n ≡ values i [MOD pin i] := by
  let all := ∏ i ∈ s, pin i
  have pos : 0 < all := Finset.prod_pos fun i _ => (prime i).pos
  have co : Nat.Coprime all (30*anchor) := Nat.coprime_prod_left_iff.mpr fun i _ => fresh i
  obtain ⟨x,hx⟩ := Nat.chineseRemainderOfFinset values pin s
    (fun i _ => (prime i).ne_zero) (fun _ _ _ _ h => disjoint h)
  obtain ⟨y,hy,hi⟩ := Nat.chineseRemainder co x initial
  let m := all*(30*anchor)
  have big : 0 < m := Nat.mul_pos pos (Nat.mul_pos (by decide) anchor_pos)
  have lift : m*(lower+1)+y ≡ y [MOD m] := Nat.ModEq.modulus_mul_add
  refine ⟨m*(lower+1)+y,?_,(lift.of_dvd (dvd_mul_left _ _)).trans hi,?_⟩
  · have h := Nat.le_mul_of_pos_left (lower+1) big
    omega
  · intro i mem
    have step := (lift.of_dvd (dvd_mul_right _ _)).trans hy
    exact (step.of_dvd (Finset.dvd_prod_of_mem _ mem)).trans (hx _ mem)

end Locks
end Planar.Street
