import Mathlib.Data.Int.ModEq
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Open power maps at a packet of odd primes

One composite modulus suffices. If u = 1 + D c with D odd and c a
unit modulo D, then the powers of u hit every residue above 1 modulo
every D-power. Maximizing D extracts a whole packet of prime powers
from u − 1 without computing individual valuations.
-/

namespace MatrixMortality.PowerSlice

variable {b L D j s : ℕ}

private theorem expansion (x : ℤ) (n : ℕ) :
    ∃ r k : ℤ, 2 * r = n * ((n : ℤ) - 1) ∧
      (1 + x) ^ n = 1 + n * x + r * x ^ 2 + k * x ^ 3 := by
  induction n with
  | zero => exact ⟨0, 0, by norm_num, by norm_num⟩
  | succ n ih =>
    obtain ⟨r, k, hr, hk⟩ := ih
    refine ⟨r + n, r + k + k * x, ?_, ?_⟩
    · push_cast
      linear_combination hr
    · rw [pow_succ, hk]
      push_cast
      ring

private theorem ratchet (odd : Odd D) {u c : ℤ} (hu : u = 1 + D * c)
    (hc : IsCoprime c (D : ℤ)) (h : ℕ) :
    ∃ a : ℤ, IsCoprime a (D : ℤ) ∧ u ^ (D ^ h) = 1 + (D : ℤ) ^ (h+1) * a := by
  induction h with
  | zero => exact ⟨c, hc, by simpa using hu⟩
  | succ h ih =>
    obtain ⟨a, ha, step⟩ := ih
    obtain ⟨r, k, hr, hk⟩ := expansion ((D : ℤ) ^ (h+1) * a) D
    obtain ⟨m, hm⟩ := odd
    have double : (D : ℤ) = 2 * m + 1 := by exact_mod_cast hm
    have half : r = D * (m : ℤ) := by
      have : 2 * r = 2 * (D * (m : ℤ)) := by
        linear_combination hr + D * double
      omega
    let w : ℤ := (D : ℤ) ^ h * m * a ^ 2 + ((D : ℤ) ^ h) ^ 2 * a ^ 3 * k
    refine ⟨a + D * w, ha.add_mul_left_left w, ?_⟩
    rw [pow_succ D, pow_mul, step, hk, half]
    simp only [w, pow_succ]
    ring

private theorem digit {a : ℤ} (cop : IsCoprime a (D : ℤ)) (pos : 0 < D) (z : ℤ) :
    ∃ k : ℕ, a * k ≡ z [ZMOD (D : ℤ)] := by
  obtain ⟨r, s, h⟩ := cop
  let k := (r * z % D).toNat
  have repr : (k : ℤ) ≡ r * z [ZMOD (D : ℤ)] := by
    dsimp [k, Int.ModEq]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_emod]
  refine ⟨k, (repr.mul_left a).trans (Int.modEq_iff_add_fac.mpr ⟨s*z, ?_⟩)⟩
  linear_combination -z * h

private theorem liftResidue {u c x z : ℤ} (pos : 0 < D) (odd : Odd D)
    (hu : u = 1 + D * c) (hc : IsCoprime c (D : ℤ))
    (hx : IsCoprime x (D : ℤ)) (hz : x ≡ z [ZMOD (D : ℤ)]) (h : ℕ) :
    ∃ i : ℕ, x * u ^ i ≡ z [ZMOD (D : ℤ) ^ (h+1)] := by
  induction h with
  | zero => exact ⟨0, by simpa using hz⟩
  | succ h ih =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨r, hr⟩ := Int.modEq_iff_add_fac.mp hi
    obtain ⟨a, ha, step⟩ := ratchet odd hu hc h
    have unit : IsCoprime u (D : ℤ) := by
      rw [hu]
      exact isCoprime_one_left.add_mul_left_left c
    obtain ⟨k, hk⟩ := digit ((hx.mul_left (unit.pow_left (m := i))).mul_left ha) pos r
    obtain ⟨w, hw⟩ := Int.modEq_iff_add_fac.mp hk
    obtain ⟨p, q, -, expand⟩ := expansion ((D : ℤ) ^ (h+1) * a) k
    refine ⟨i + D ^ h * k, Int.modEq_iff_add_fac.mpr ?_⟩
    refine ⟨w - x * u ^ i * (p * (D : ℤ) ^ h * a ^ 2 +
      q * ((D : ℤ) ^ h) ^ 2 * D * a ^ 3), ?_⟩
    rw [hr, hw, pow_add u, pow_mul u, step, expand]
    simp only [pow_succ]
    ring

/-- Enlarge L to a full primary divisor of n, still avoiding f. -/
private theorem saturate {n f : ℕ} (pos : 0 < n) (hL : L ∣ n) (avoid : L.Coprime f) :
    ∃ D c : ℕ, 0 < D ∧ L ∣ D ∧ D.Coprime f ∧ n = D * c ∧ c.Coprime D := by
  let valid (d : ℕ) := L ∣ d ∧ d ∣ n ∧ d.Coprime f
  let D := Nat.findGreatest valid n
  have witness : valid L := ⟨dvd_refl _, hL, avoid⟩
  have best : valid D := Nat.findGreatest_spec (Nat.le_of_dvd pos hL) witness
  have live := Nat.pos_of_dvd_of_pos best.2.1 pos
  obtain ⟨c, hc⟩ := best.2.1
  refine ⟨D, c, live, best.1, best.2.2, hc, Nat.coprime_of_dvd' ?_⟩
  intro p hp pc pd
  have larger : D < D * p := by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt live
  have divides : D * p ∣ n := hc ▸ mul_dvd_mul_left D pc
  have keeps : (D * p).Coprime f :=
    best.2.2.mul_left (best.2.2.of_dvd_left pd)
  have impossible : ¬valid (D * p) :=
    Nat.findGreatest_is_greatest larger (Nat.le_of_dvd pos divides)
  exact (impossible ⟨dvd_mul_of_dvd_left best.1 p, divides, keeps⟩).elim

/-- Every small neighborhood at the packet L lifts to arbitrary precision,
on a subprogression of the given exponents. -/
theorem powerWindow {f : ℕ} (base : 1 < b) (step : 0 < s)
    (packet : 0 < L) (away : L.Coprime (2 * b * f)) (j : ℕ) :
    ∃ D : ℕ, 0 < D ∧ L ∣ D ∧ D.Coprime (2 * b * f) ∧
      ∀ (z : ℤ), (b : ℤ) ^ j ≡ z [ZMOD (D : ℤ)] → ∀ h : ℕ,
        ∃ x y : ℕ, 0 < y ∧ ∀ t : ℕ,
          (b : ℤ) ^ (j + s * (x + y * t)) ≡ z [ZMOD (D : ℤ) ^ h] := by
  let J := s * L.totient
  have Jpos := Nat.mul_pos step (Nat.totient_pos.mpr packet)
  have large : 1 < b ^ J := one_lt_pow₀ base Jpos.ne'
  have start : b ^ J ≡ 1 [MOD L] := by
    have unit := away.of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left b 2) f)
    rw [show J = L.totient * s from mul_comm .., pow_mul]
    simpa using (Nat.ModEq.pow_totient unit.symm).pow s
  obtain ⟨D, c, pos, hL, cop, eq, primitive⟩ :=
    saturate (show 0 < b ^ J - 1 by omega) ((Nat.modEq_iff_dvd' large.le).mp start.symm) away
  have odd := Nat.coprime_two_right.mp
    (cop.of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right 2 b) f))
  have unit : b.Coprime D :=
    (cop.of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left b 2) f)).symm
  have hu : (b : ℤ) ^ J = 1 + D * (c : ℤ) := by
    exact_mod_cast (show b ^ J = 1 + D * c by omega)
  refine ⟨D, pos, hL, cop, ?_⟩
  intro z hz h
  have hc : IsCoprime (c : ℤ) (D : ℤ) := by simpa using primitive
  have hx : IsCoprime (b : ℤ) (D : ℤ) := by simpa using unit
  obtain ⟨i, hi⟩ := liftResidue pos odd hu hc hx.pow_left hz h
  have hit : (b : ℤ) ^ (j + J*i) ≡ z [ZMOD (D : ℤ) ^ h] := by
    rw [pow_add, pow_mul]
    exact hi.of_dvd (pow_dvd_pow _ (by omega))
  let m := (D ^ h).totient
  have period : (b : ℤ) ^ m ≡ 1 [ZMOD (D : ℤ) ^ h] := by
    simpa using Int.natCast_modEq_iff.mpr (Nat.ModEq.pow_totient (unit.pow_right h))
  refine ⟨L.totient * i, m, Nat.totient_pos.mpr (pow_pos pos _), ?_⟩
  intro t
  have full : (b : ℤ) ^ (m * (s*t)) ≡ 1 [ZMOD (D : ℤ) ^ h] := by
    rw [pow_mul]
    simpa using period.pow (s*t)
  rw [show j + s * (L.totient * i + m * t) = j + J*i + m*(s*t) by
    dsimp [J]
    ring,
    pow_add]
  simpa only [mul_one] using hit.mul full

end MatrixMortality.PowerSlice
