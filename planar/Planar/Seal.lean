import Planar.Program
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Nth

/-!
# The address parameters

A slot t represents length K·y−B+t. Each slot gets a prime divisor
which distinguishes it from every other possible landing. The stride K
must also preserve the counter modulo 72.
-/

namespace Planar.Drum
open Mortality Sieve

/-- The translation. Its factors keep the phase and register independent. -/
abbrev period := modulus*(5*width)

/-- Height of the range of legal slots. -/
abbrev limit := 300*period

theorem period_pos : 0<period := by decide
theorem period_low : period%72=1 := by decide

/-- Distinct primes above all cleared slot expressions. -/
noncomputable def pin (i : Nat) := Nat.nth Nat.Prime (10000*period+i+1)

theorem prime (i : Nat) : Nat.Prime (pin i) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOf_prime _

theorem large (i : Nat) : 10000*period < pin i := by
  have h := (Nat.nth_strictMono Nat.infinite_setOf_prime).id_le (10000*period+i+1)
  exact lt_of_lt_of_le (show 10000*period<10000*period+i+1 by omega) h

theorem disjoint {i j : Nat} (ne : i ≠ j) : Nat.Coprime (pin i) (pin j) := by
  refine (Nat.coprime_primes (prime _) (prime _)).mpr fun h => ne ?_
  have eq := (Nat.nth_strictMono Nat.infinite_setOf_prime).injective h
  omega

theorem fresh (i : Nat) : Nat.Coprime (pin i) (72*period) :=
  (prime i).coprime_iff_not_dvd.mpr fun h =>
    (not_lt_of_ge (Nat.le_of_dvd (by decide : 0 < 72*period) h))
      ((by decide : 72*period≤10000*period).trans_lt (large i))

/-- Arbitrarily large solutions, with a separate small-prime condition. -/
theorem realize (s : Finset Nat) (values : Nat → Nat) (initial lower : Nat) :
    ∃ n > lower, n ≡ initial [MOD 72*period] ∧ ∀ i ∈ s, n ≡ values i [MOD pin i] := by
  let all := ∏ i ∈ s, pin i
  have pos : 0 < all := Finset.prod_pos fun i _ => (prime i).pos
  have co : Nat.Coprime all (72*period) := Nat.coprime_prod_left_iff.mpr fun i _ => fresh i
  obtain ⟨x,hx⟩ := Nat.chineseRemainderOfFinset values pin s
    (fun i _ => (prime i).ne_zero) (fun _ _ _ _ h => disjoint h)
  obtain ⟨y,hy,hi⟩ := Nat.chineseRemainder co x initial
  let m := all*(72*period)
  have big : 0 < m := Nat.mul_pos pos (by decide : 0<72*period)
  have lift : m*(lower+1)+y ≡ y [MOD m] := Nat.ModEq.modulus_mul_add
  refine ⟨m*(lower+1)+y,?_,(lift.of_dvd (dvd_mul_left _ _)).trans hi,?_⟩
  · have h := Nat.le_mul_of_pos_left (lower+1) big
    omega
  · intro i mem
    have step := (lift.of_dvd (dvd_mul_right _ _)).trans hy
    exact (step.of_dvd (Finset.dvd_prod_of_mem _ mem)).trans (hx _ mem)

/-- Parameters fixed once for the entire undecidability family. -/
structure Scale where
  /-- Common shift making each slot divisible by its own prime. -/
  bias : Nat
  /-- Distance between successive counter values at one slot. -/
  stride : Nat
  wide : 10000*period < bias
  room : bias+1000*period < stride
  offset : 72*period ∣ bias
  high : period ∣ stride
  low : stride%72=1
  stamp : ∀ t ≤ limit, bias ≡ t [MOD pin t]
  clear : ∀ t ≤ limit, pin t ∣ stride

theorem scale_exists : Nonempty Scale := by
  let s := Finset.range (limit+1)
  obtain ⟨B,wide,hB,mark⟩ := realize s id 0 (10000*period)
  obtain ⟨K,space,hK,unit⟩ := realize s (fun _ => 0) period (B+1000*period)
  have big : period ∣ 72*period := dvd_mul_left _ _
  have low : 72 ∣ 72*period := dvd_mul_right _ _
  exact ⟨⟨B,K,wide,space,Nat.modEq_zero_iff_dvd.mp hB,
    Nat.modEq_zero_iff_dvd.mp ((hK.of_dvd big).trans (dvd_refl period).modEq_zero_nat),
    Eq.trans (hK.of_dvd low) (by decide),
    fun t ht => mark t (Finset.mem_range.mpr (by omega)),
    fun t ht => Nat.modEq_zero_iff_dvd.mp (unit t (Finset.mem_range.mpr (by omega)))⟩⟩

end Planar.Drum
