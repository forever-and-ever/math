import MatrixMortality.ReciprocalMoves
import Mathlib.Data.Nat.Size

/-!
# Mersenne factors in independent digit languages

The first run of translations guesses a numerator. The second reciprocal
forces it to equal the number specified by the last block of digits.
-/

namespace MatrixMortality.Reciprocal

variable {j t r q A Z : ℕ}

theorem trial_odd (pos : 0 < j) (t : ℕ) : Odd (trial j t) := by
  have even (k : ℕ) (h : 0 < k) : 2^k % 2 = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_pow_self _ h.ne')
  rw [Nat.odd_iff, trial, Nat.add_mod, Nat.mul_mod, even _ (Nat.succ_pos j),
    Nat.add_mod 1, even _ pos]
  norm_num

private theorem unique (pos : 0 < j) (odd : Odd A)
    (hit : 2^q * (2^r * trial j t) = A * (2^(j+1) + Z*(2^r * trial j t))) :
    A = trial j t := by
  have cop := Nat.coprime_two_right.mpr odd
  have other := Nat.coprime_two_right.mpr (trial_odd pos t)
  have primitive : (trial j t).Coprime (2^(j+1) + Z*(2^r * trial j t)) := by
    rw [← mul_assoc, Nat.coprime_add_mul_right_right]
    exact other.pow_right _
  refine Nat.dvd_antisymm ?_ ?_
  · refine (cop.pow_right r).dvd_of_dvd_mul_left ((cop.pow_right q).dvd_of_dvd_mul_left ?_)
    rw [hit]
    exact dvd_mul_right _ _
  · refine primitive.dvd_of_dvd_mul_right ?_
    rw [← hit]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

private theorem power_lock {a b k p : ℕ} (odd : Odd a) (pos : 0 < p)
    (eq : 2^k * 2^p = 2^b + 2^k * a) : b = k ∧ a + 1 = 2^p := by
  have div : 2^k ∣ 2^b :=
    (Nat.dvd_add_left (dvd_mul_right _ a)).mp (eq ▸ dvd_mul_right _ _)
  have le := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp div
  have inner : 2^p = 2^(b-k) + a := by
    refine Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k) ?_
    rw [mul_add, ← pow_add 2 k (b-k), Nat.add_sub_of_le le, eq]
  have same : b = k := by
    by_contra bad
    have even (i : ℕ) (h : 0 < i) : 2^i % 2 = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_pow_self _ h.ne')
    have m := congrArg (· % 2) inner
    rw [even p pos, Nat.add_mod, even (b-k) (by omega), Nat.odd_iff.mp odd] at m
    contradiction
  rw [same, Nat.sub_self, pow_zero, add_comm] at inner
  exact ⟨same, inner.symm⟩

theorem decoded (pos : 0 < j) (a : Odd A) (z : Odd Z) :
    hits j (spell t r q A Z) ↔ A = trial j t ∧ r = j+1 ∧ A*Z+1 = 2^(q+Z.bits.length) := by
  rw [hit_equation _ _ _ _ _ _ a.pos]
  constructor
  · intro hit
    have same := unique pos a hit
    have cancel : 2^r * 2^(q+Z.bits.length) = 2^(j+1) + 2^r * (A*Z) := by
      refine Nat.eq_of_mul_eq_mul_left a.pos ?_
      rw [← same] at hit
      convert hit using 1 <;> ring
    have live : Z.bits ≠ [] := by
      intro empty
      have val := bits Z
      rw [empty, binary] at val
      exact z.pos.ne val
    obtain ⟨length, product⟩ := power_lock (Nat.odd_mul.mpr ⟨a,z⟩)
      (by have := List.length_pos_iff.mpr live; omega) cancel
    exact ⟨same, length.symm, product⟩
  · rintro ⟨same, power, prod⟩
    rw [← same, power, ← prod]
    ring

/-- The language depends on the two sets of integers, not on the launch
point. The two inner padding lengths are unrelated in its definition. -/
def program (P Q : ℕ → Prop) (w : List Move) :=
  ∃ t r q A Z, Odd A ∧ Odd Z ∧ P A ∧ Q Z ∧ w = spell t r q A Z

/-- Parameter j fixes the exact number of terminal zeros of A−1. -/
def factors (P Q : ℕ → Prop) (j : ℕ) :=
  ∃ t Z k, P (trial j t) ∧ Q Z ∧ Odd Z ∧ trial j t * Z + 1 = 2^k

theorem incidence (P Q : ℕ → Prop) (pos : 0 < j) :
    (∃ w, program P Q w ∧ hits j w) ↔ factors P Q j := by
  constructor
  · rintro ⟨w, ⟨t,r,q,A,Z,a,z,l,v,rfl⟩, hit⟩
    obtain ⟨rfl, _, product⟩ := (decoded pos a z).mp hit
    exact ⟨t,Z,_,l,v,z,product⟩
  · rintro ⟨t,Z,k,l,v,z,prod⟩
    have a := trial_odd pos t
    have len : Z.bits.length ≤ k := by
      rw [Nat.size_eq_bits_len, Nat.size_le]
      have := Nat.le_mul_of_pos_left Z a.pos
      omega
    refine ⟨_, ⟨t,j+1,k-Z.bits.length,_,_,a,z,l,v,rfl⟩, (decoded pos a z).mpr ?_⟩
    rw [Nat.sub_add_cancel len]
    exact ⟨rfl,rfl,prod⟩

/-- Every admissible low prefix extends to a positive Mersenne cofactor,
with at least one further bit. The power may be chosen arbitrarily large. -/
theorem extend (odd : Odd A) (l : ℕ) :
    ∃ Z k : ℕ, 2^l ≤ Z ∧ Odd Z ∧ A*Z+1 = 2^k := by
  let k := A.totient * (A+l+1)
  have cop := Nat.coprime_two_left.mpr odd
  have order : (1 : ℕ) ≡ 2^k [MOD A] := by
    simpa only [one_pow, k, ← pow_mul] using
      ((Nat.ModEq.pow_totient cop).pow (A+l+1)).symm
  have high : A+l+1 ≤ k := Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr odd.pos)
  have bound : A * 2^l < 2^k := calc
    A * 2^l < 2^A * 2^l := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos _)
    _ = 2^(A+l) := (pow_add _ _ _).symm
    _ < 2^k := Nat.pow_lt_pow_right (by decide) high
  obtain ⟨Z, eq⟩ := (Nat.modEq_iff_dvd' (Nat.two_pow_pos k)).mp order
  have prod : A*Z+1 = 2^k := by omega
  have even : 2^k % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega))
  have both := Nat.odd_mul.mp (show Odd (A*Z) from Nat.odd_iff.mpr (by omega))
  refine ⟨Z,k,?_,both.2,prod⟩
  by_contra! tiny
  have := Nat.mul_lt_mul_of_pos_left tiny odd.pos
  omega

end MatrixMortality.Reciprocal
