import MatrixMortality.PowerWindow
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.LinearCombination

/-!
# Prime products between two congruences

The sole sieve hypothesis concerns ordinary primes and products of
three fixed primes in their residue fields. The power, exponent,
matrix entries and progressions to be hit do not occur in it.
-/

namespace MatrixMortality.PowerSlice

/-- Nonzero squares are products of three fixed auxiliary primes at
arbitrarily large primes in an admissible progression. The progression
has residue −1 modulo 16M and u modulo v. See §Squares in D2-S41. -/
def SquareSieve : Prop :=
  ∀ (l m n : ℕ), l.Prime → m.Prime → n.Prime → l < m → m < n →
  ∀ (M v : ℕ) (u : ℤ), 0 < M → 0 < v → v.Coprime (2*M) →
    IsCoprime u (v : ℤ) → IsCoprime (u-1) (v : ℤ) →
  ∀ bound : ℕ, ∃ P : ℕ, bound < P ∧ ∃ hP : P.Prime,
    (P : ℤ) ≡ -1 [ZMOD (16 * (M : ℤ))] ∧ (P : ℤ) ≡ u [ZMOD (v : ℤ)] ∧
    ∀ z : ℤ, @legendreSym P ⟨hP⟩ z = 1 →
      ∃ i j k : ℕ, z ≡ (l : ℤ)^i * (m : ℤ)^j * (n : ℤ)^k [ZMOD (P : ℤ)]

variable {M R b j s : ℕ} {d e x y : ℤ}

theorem coprimeOfMod (mod : x ≡ y [ZMOD d]) (unit : IsCoprime x d) :
    IsCoprime y d := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_add_fac.mp mod
  rw [hk]
  exact unit.add_mul_left_left k

theorem merge (cop : IsCoprime d e) (hd : x ≡ y [ZMOD d]) (he : x ≡ y [ZMOD e]) :
    x ≡ y [ZMOD d * e] :=
  Int.modEq_iff_dvd.mpr (cop.mul_dvd (Int.modEq_iff_dvd.mp hd) (Int.modEq_iff_dvd.mp he))

theorem crt (cop : IsCoprime d e) (x y : ℤ) :
    ∃ z : ℤ, z ≡ x [ZMOD d] ∧ z ≡ y [ZMOD e] := by
  obtain ⟨i, k, h⟩ := cop
  refine ⟨x + d * (i * (y - x)), Int.modEq_add_fac_self, ?_⟩
  refine Int.modEq_iff_add_fac.mpr ⟨k * (y - x), ?_⟩
  linear_combination (x - y) * h

theorem primeAvoids {p : ℕ} (prime : p.Prime) (nz : x ≠ 0) (large : x.natAbs < p) :
    IsCoprime x (p : ℤ) := by
  have clean := prime.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr nz) large)
  simpa [Int.isCoprime_iff_nat_coprime] using clean.symm

private theorem packetPrime (M f t : ℕ) (level : 0 < M) (live : 0 < f) :
    ∃ l : ℕ, t < l ∧ l.Prime ∧ l.Coprime f ∧ (l : ℤ) ≡ 1 [ZMOD (M : ℤ)] := by
  obtain ⟨l, large, prime, mod⟩ := Nat.forall_exists_prime_gt_and_zmodEq
    (t + f) (q := M) level.ne' (a := 1) isCoprime_one_left
  exact ⟨l, by omega, prime, prime.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt live (by omega)), mod⟩

/-- A whole packet of factors of D is available to represent any nonzero
square. The choice of packet precedes the choice of progression. -/
private theorem packet (sieve : SquareSieve) (level : 0 < M) (f : ℕ) (live : 0 < f) :
    ∃ L : ℕ, 0 < L ∧ L.Coprime f ∧
    ∀ (v : ℕ) (u : ℤ), 0 < v → v.Coprime (2*M) →
      IsCoprime u (v : ℤ) → IsCoprime (u-1) (v : ℤ) →
    ∃ P : ℕ, M < P ∧ ∃ hP : P.Prime,
      (P : ℤ) ≡ -1 [ZMOD (16 * (M : ℤ))] ∧ (P : ℤ) ≡ u [ZMOD (v : ℤ)] ∧
      ∀ z : ℤ, @legendreSym P ⟨hP⟩ z = 1 →
        ∃ Q : ℤ, Q ≡ 1 [ZMOD (M : ℤ)] ∧ z ≡ Q [ZMOD (P : ℤ)] ∧
          ∃ h : ℕ, Q ∣ (L : ℤ)^h := by
  obtain ⟨l, -, lp, lf, lm⟩ := packetPrime M f 0 level live
  obtain ⟨m, sm, mp, mf, mm⟩ := packetPrime M f l level live
  obtain ⟨n, sn, np, nf, nm⟩ := packetPrime M f m level live
  refine ⟨l * m * n, Nat.mul_pos (Nat.mul_pos lp.pos mp.pos) np.pos,
    (lf.mul_left mf).mul_left nf, ?_⟩
  intro v u pos cop hu prev
  obtain ⟨P, large, hP, pM, pv, cover⟩ :=
    sieve l m n lp mp np sm sn M v u level pos cop hu prev M
  refine ⟨P, large, hP, pM, pv, ?_⟩
  intro z hz
  obtain ⟨i, j, k, mod⟩ := cover z hz
  refine ⟨_, ?_, mod, i+j+k, ?_⟩
  · simpa only [one_pow, mul_one] using ((lm.pow i).mul (mm.pow j)).mul (nm.pow k)
  · simp only [Nat.cast_mul, mul_pow]
    exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega)))
      (pow_dvd_pow _ (by omega))

theorem normalize {u z : ℤ} (unit : IsCoprime u d)
    (first : IsCoprime z d) (second : IsCoprime (z - u) d) :
    ∃ y : ℤ, u * y ≡ z [ZMOD d] ∧ IsCoprime y d ∧ IsCoprime (y-1) d := by
  obtain ⟨i, k, h⟩ := unit
  have matchZ : u * (i*z) ≡ z [ZMOD d] := by
    refine Int.modEq_iff_add_fac.mpr ⟨k*z, ?_⟩
    linear_combination -z * h
  have matchU : u * (i*z-1) ≡ z-u [ZMOD d] := by
    rw [mul_sub, mul_one]
    exact matchZ.sub (Int.ModEq.refl _)
  exact ⟨i*z, matchZ, (coprimeOfMod matchZ.symm first).of_mul_left_right,
    (coprimeOfMod matchU.symm second).of_mul_left_right⟩

/-- The sieve gives a prime P; its square cover gives Q; the open power
map gives a whole progression of exponents, in this order. -/
theorem bridge (sieve : SquareSieve) (level : 0 < M)
    (base : 1 < b) (step : 0 < s) (pos : 0 < R) (clean : R.Coprime (2*M))
    (first : IsCoprime x (R : ℤ)) (second : IsCoprime (x-1) (R : ℤ))
    (u : ℤ) (nz : u ≠ 0) (different : (b : ℤ)^j ≠ u)
    (z : ℤ) (square : ∀ P : ℕ, ∀ hP : P.Prime,
      P % 4 = 3 → (P : ℤ) ≡ x [ZMOD (R : ℤ)] → @legendreSym P ⟨hP⟩ z = 1) :
    ∃ (P Q : ℤ) (r t : ℕ), 0 < t ∧
      P ≡ -1 [ZMOD (M : ℤ)] ∧ P ≡ x [ZMOD (R : ℤ)] ∧
      Q ≡ 1 [ZMOD (M : ℤ)] ∧ z ≡ Q [ZMOD P] ∧
      ∀ k : ℕ, u * P ≡ (b : ℤ) ^ (j + s * (r + t*k)) [ZMOD Q] := by
  let F := M * R * u.natAbs * ((b : ℤ)^j - u).natAbs
  have Fu := Int.natAbs_pos.mpr nz
  have Fd := Int.natAbs_pos.mpr (sub_ne_zero.mpr different)
  have live : 0 < 2 * b * F := by
    unfold F
    positivity
  obtain ⟨L, lp, avoid, select⟩ := packet sieve level _ live
  obtain ⟨D, dp, ld, away, liftD⟩ := powerWindow base step lp avoid j
  have free : IsCoprime (D : ℤ) (2 * (b : ℤ) * (M * (R : ℤ) * u * ((b : ℤ)^j - u))) := by
    simpa [Int.isCoprime_iff_nat_coprime, Int.natAbs_mul, F] using away
  have dMR := free.of_mul_right_right.of_mul_right_left.of_mul_right_left
  have dM : D.Coprime (2*M) := by
    have two : IsCoprime (D : ℤ) 2 := free.of_mul_right_left.of_mul_right_left
    simpa [Int.isCoprime_iff_nat_coprime, Int.natAbs_mul] using two.mul_right dMR.of_mul_right_left
  obtain ⟨y, target, unit, prev⟩ := normalize
    free.of_mul_right_right.of_mul_right_left.of_mul_right_right.symm
    free.of_mul_right_left.of_mul_right_right.symm.pow_left
    free.of_mul_right_right.of_mul_right_right.symm
  obtain ⟨w, wr, wd⟩ := crt dMR.of_mul_right_right.symm x y
  have good : IsCoprime w ((R * D : ℕ) : ℤ) := by
    rw [Nat.cast_mul]
    exact (coprimeOfMod wr.symm first).mul_right (coprimeOfMod wd.symm unit)
  have better : IsCoprime (w-1) ((R * D : ℕ) : ℤ) := by
    rw [Nat.cast_mul]
    exact (coprimeOfMod (wr.symm.sub (Int.ModEq.refl _)) second).mul_right
      (coprimeOfMod (wd.symm.sub (Int.ModEq.refl _)) prev)
  obtain ⟨P, -, hP, pM, pw, cover⟩ := select _ _ (Nat.mul_pos pos dp)
    (clean.mul_left dM) good better
  have precise : (P : ℤ) ≡ w [ZMOD (R : ℤ) * D] := by simpa only [Nat.cast_mul] using pw
  have pr := (precise.of_mul_right _).trans wr
  have pd := (precise.of_mul_left _).trans wd
  have sign : P % 4 = 3 := by
    have four : (P : ℤ) ≡ -1 [ZMOD 4] := pM.of_dvd (dvd_mul_of_dvd_left (by decide) _)
    unfold Int.ModEq at four
    omega
  obtain ⟨Q, qm, zq, h, qh⟩ := cover z (square P hP sign pr)
  obtain ⟨r, t, ht, hit⟩ := liftD (u * P) ((pd.mul_left u).trans target).symm h
  refine ⟨P, Q, r, t, ht, pM.of_mul_left _, pr, qm, zq, ?_⟩
  intro k
  have divides : Q ∣ (D : ℤ)^h := qh.trans (pow_dvd_pow_of_dvd (by exact_mod_cast ld) _)
  exact (hit k).symm.of_dvd divides

end MatrixMortality.PowerSlice
