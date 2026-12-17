import Planar.RelayCircuit

/-!
# An integral model of independent phases

Use one distinct prime per formal offset. Vary its intended coarse
location by the reciprocal of that prime, measured in millionths of
a frame. A collision modulo a frame then gives a separate congruence
on every formal coefficient. These primes have no connection to the
prime used for reading digits.
-/

namespace Planar.Relay
open Finset

noncomputable section
open Classical Finset

/-- Integer offsets in a cyclic frame, in units of one protected cell.
The reference positions are given in millionths. -/
structure Compass {ι : Type} [Fintype ι] (coarse : ι → ℤ) where
  /-- Scale of one millionth of a frame. -/
  unit : ℤ
  /-- The chosen offsets. -/
  pos : ι → ℤ
  size : 1000 ≤ unit
  near : ∀ i, coarse i*unit < pos i ∧ pos i ≤ (coarse i+1)*unit
  apart : ∀ w : ι → ℤ, (∀ i, -600 ≤ w i ∧ w i ≤ 600) →
    unit ∣ ∑ i, w i * pos i → ∀ i, w i = 0

namespace Compass

variable {ι : Type} [Fintype ι]

private def prime (i : ι) := Nat.nth Nat.Prime ((Fintype.equivFin ι i).val + 1000)

private theorem large (i : ι) : 1000 ≤ prime i :=
  le_trans (Nat.le_add_left _ _) ((Nat.nth_strictMono Nat.infinite_setOf_prime).id_le _)

private theorem coprime {i j : ι} (ne : i ≠ j) : (prime i).Coprime (prime j) := by
  refine (Nat.coprime_primes (Nat.prime_nth_prime _) (Nat.prime_nth_prime _)).mpr ?_
  intro eq
  have idx := (Nat.nth_strictMono Nat.infinite_setOf_prime).injective eq
  exact ne ((Fintype.equivFin ι).injective (Fin.ext (Nat.add_right_cancel idx)))

private def rest (i : ι) := ∏ j ∈ univ.erase i, prime j
private def volume (ι : Type) [Fintype ι] := ∏ j : ι, prime j

private theorem product (i : ι) : prime i * rest i = volume ι :=
  mul_prod_erase univ prime (mem_univ i)

private theorem positive (i : ι) : 0 < rest i :=
  Finset.prod_pos fun j _ => lt_of_lt_of_le (by decide : 0 < 1000) (large j)

private theorem other {i j : ι} (ne : j ≠ i) : (prime i : ℤ) ∣ (rest j : ℤ) :=
  Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem prime (mem_erase.mpr ⟨ne.symm,mem_univ _⟩))

private theorem erase (w : ι → ℤ) (bounds : ∀ i, -600 ≤ w i ∧ w i ≤ 600)
    (hit : (volume ι:ℤ) ∣ ∑ i, w i * (rest i:ℤ)) (i : ι) : w i = 0 := by
  have room : (prime i:ℤ) ∣ volume ι :=
    Int.natCast_dvd_natCast.mpr ⟨_,(product i).symm⟩
  have small : (prime i:ℤ) ∣ ∑ j ∈ univ.erase i, w j * (rest j:ℤ) :=
    Finset.dvd_sum fun _ h => dvd_mul_of_dvd_right (other (mem_erase.mp h).1) _
  have one := dvd_sub (room.trans hit) small
  rw [sum_erase_eq_sub (mem_univ i),sub_sub_cancel,Int.natCast_dvd,Int.natAbs_mul,
    Int.natAbs_natCast] at one
  have unit : (prime i).Coprime (rest i) :=
    Nat.Coprime.prod_right fun _ h => coprime (mem_erase.mp h).1.symm
  have fit : (w i).natAbs < prime i := by have := large i; have := bounds i; omega
  exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt (unit.dvd_of_dvd_mul_right one) fit)

/-- Every finite alphabet admits simultaneous phase choices in the
prescribed intervals. -/
theorem provide [Nonempty ι] (coarse : ι → ℤ) : Nonempty (Compass coarse) := by
  have low (i : ι) : 1000 ≤ volume ι ∧ rest i ≤ volume ι := by
    rw [← product i]
    have l := large i
    exact ⟨l.trans (Nat.le_mul_of_pos_right _ (positive i)),
      Nat.le_mul_of_pos_left _ (by omega)⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨⟨volume ι,fun i => coarse i*(volume ι:ℤ)+rest i,?_,?_,?_⟩⟩
  · exact_mod_cast (low i).1
  · intro j
    have pos := positive j
    have le := (low j).2
    rw [add_mul,one_mul]
    omega
  · intro w bounds hit
    refine erase w bounds ?_
    simp only [mul_add,← mul_assoc,Finset.sum_add_distrib,← Finset.sum_mul] at hit
    exact (dvd_add_right (dvd_mul_left _ _)).mp hit

end Compass
end

end Planar.Relay
