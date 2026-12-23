import MatrixMortality.TransitColor
import Mathlib.NumberTheory.Multiplicity

/-!
# The price of permitting half-translations

A block of k half-translations has rows (2,k) and (0,2). Even an
unbounded block changes the denominator color at an odd slope by
at most one power of two in either direction.
-/

namespace MatrixMortality.Transit

open PowerSlice

/-- The initial column is (0,1). Count translation blocks, not letters.
Adjacent blocks and blocks of length zero are allowed. -/
inductive HalfRun (n : ℤ) : ℕ → ℤ → ℤ → Prop where
  | start : HalfRun n 0 0 1
  | pay {i : ℕ} {p q : ℤ} (past : HalfRun n i p q) (k : ℕ) :
      HalfRun n (i+1) (2*p+k*q) (2*q)
  | bend {i : ℕ} {p q : ℤ} (past : HalfRun n i p q) :
      HalfRun n i (n*p) (q-n*p)

/-- Target 1/r. -/
def Stint (n r i : ℕ) : Prop :=
  ∃ k : ℤ, k ≠ 0 ∧ HalfRun n i k (k*r)

/-- A representative below the level, half a turn from 1 in the
quotient of the units by sign. -/
def far (k : ℕ) : ℕ := 2^(3^k / 2) % 3^(k+1)

variable {n : ℕ} {p q x y : ℤ} {i : ℕ}

private theorem HalfRun.weight (path : HalfRun n i p q) (odd : Odd n) :
    q ≡ (2 : ℤ)^i [ZMOD (n : ℤ)] ∧ ∃ u v : ℤ, u*p + v*q = 4^i := by
  have two : IsCoprime (2 : ℤ) (n : ℤ) := by
    exact_mod_cast Nat.coprime_two_left.mpr odd
  induction path with
  | start => exact ⟨by simp, 0, 1, by ring⟩
  | @pay i p q _ t ih =>
    obtain ⟨mod, u, v, bezout⟩ := ih
    refine ⟨by simpa only [pow_succ'] using mod.mul_left 2, 2*u, 2*v-t*u, ?_⟩
    rw [pow_succ]
    linear_combination 4*bezout
  | @bend i p q _ ih =>
    obtain ⟨mod, u, v, bezout⟩ := ih
    obtain ⟨a, b, unit⟩ := (coprimeOfMod mod.symm two.pow_left).symm
    refine ⟨by simpa using mod, u*a+u*p*b+v, u*p*b+v, ?_⟩
    linear_combination bezout + u*p*unit

private theorem oddSlope (k : ℕ) : Odd (3^k) := (show Odd 3 by decide).pow

theorem far_spec (k : ℕ) :
    0 < far k ∧ far k < 3^(k+1) ∧ IsCoprime (far k : ℤ) ((3^(k+1) : ℕ) : ℤ) ∧
      (far k : ℤ) ≡ 2^(3^k / 2) [ZMOD ((3^(k+1) : ℕ) : ℤ)] := by
  have mod : (far k : ℤ) ≡ 2^(3^k / 2) [ZMOD ((3^(k+1) : ℕ) : ℤ)] := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      Int.natCast_modEq_iff.mpr (show far k ≡ 2^(3^k / 2) [MOD 3^(k+1)] from
        Nat.mod_mod _ _)
  have two : IsCoprime (2 : ℤ) ((3^(k+1) : ℕ) : ℤ) := by
    exact_mod_cast Nat.coprime_two_left.mpr (oddSlope (k+1))
  have unit := coprimeOfMod mod.symm two.pow_left
  refine ⟨?_, Nat.mod_lt _ (by positivity), unit, mod⟩
  have live : 1 < 3^(k+1) := one_lt_pow₀ (by decide) (Nat.succ_ne_zero _)
  by_contra! dead
  have zero : (far k : ℤ) = 0 := by omega
  have bad := Int.isUnit_iff.mp (unit.symm.isUnit_of_dvd (zero ▸ dvd_zero _))
  omega

private theorem fullOrder {d k : ℕ} (pos : 0 < d) (cycle : 1 ≡ 4^d [MOD 3^(k+1)]) :
    3^k ≤ d := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have big : 1 < 4^d := one_lt_pow₀ (by decide) pos.ne'
  have val := (padicValNat_dvd_iff_le (show 4^d-1 ≠ 0 by omega)).mp
    ((Nat.modEq_iff_dvd' big.le).mp cycle)
  have lift : padicValNat 3 (4^d-1) = 1 + padicValNat 3 d := by
    simpa using padicValNat.pow_sub_pow (p := 3) (x := 4) (y := 1)
      (by decide) (by decide) (by decide) (by decide) pos.ne'
  exact Nat.le_of_dvd pos ((padicValNat_dvd_iff_le pos.ne').mpr (by omega))

/-- This direction uses no sieve assumption. -/
theorem exponentialBlocks (k : ℕ) (hit : Stint (3^(k+1)) (far k) i) :
    3^k / 2 ≤ i := by
  obtain ⟨p, -, path⟩ := hit
  obtain ⟨color, u, v, bezout⟩ := path.weight (oddSlope _)
  have lost : p ∣ (2 : ℤ)^(2*i) := by
    refine ⟨u+v*far k, ?_⟩
    rw [pow_mul, show (2 : ℤ)^2 = 4 by rfl]
    linear_combination -bezout
  have factors : p.natAbs ∣ 2^(2*i) := by simpa using Int.natAbs_dvd_natAbs.mpr lost
  obtain ⟨j, budget, size⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp factors
  have scale (t : ℕ) : ((2 : ℤ)^t)^2 = (4 : ℤ)^t := by
    rw [← pow_mul, mul_comm t 2, pow_mul]
    rfl
  have square : p^2 = (4 : ℤ)^j := by
    have eq : p.natAbs = ((2 : ℤ)^j).natAbs := by simpa using size
    rw [← scale]
    rcases Int.natAbs_eq_natAbs_iff.mp eq with pos | neg
    · rw [pos]
    · rw [neg, neg_sq]
  let d := 3^k / 2
  have step : p*(2 : ℤ)^d ≡ 2^i [ZMOD ((3^(k+1) : ℕ) : ℤ)] :=
    ((far_spec k).2.2.2.symm.mul_left p).trans color
  have turn : (4 : ℕ)^(j+d) ≡ 4^i [MOD 3^(k+1)] := by
    refine Int.natCast_modEq_iff.mp ?_
    simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, pow_add, mul_pow, square, scale]
      using step.pow 2
  by_contra! short
  have low : 0 < j+d-i := by unfold d; omega
  have unit : Nat.Coprime 3 4 := by decide
  have cycle : 1 ≡ 4^(j+d-i) [MOD 3^(k+1)] := by
    refine Nat.ModEq.cancel_left_of_coprime ((unit.pow_left (k+1)).pow_right i).gcd_eq_one ?_
    rw [mul_one, ← pow_add, show i+(j+d-i) = j+d by omega]
    exact turn.symm
  have tooLong := fullOrder low cycle
  have : 3^k ≤ j + 3^k/2 - i := tooLong
  omega

private theorem renew (odd : Odd n) (d : ℕ) :
    ∃ p q : ℤ, HalfRun n d p q ∧ Odd q := by
  induction d with
  | zero => exact ⟨0, 1, .start, by decide⟩
  | succ d ih =>
    obtain ⟨p, q, past, oq⟩ := ih
    refine ⟨_, _, (past.pay 1).bend, ?_⟩
    have onset : Odd (2*p + (↑(1 : ℕ) : ℤ)*q) := by
      have red := Int.odd_iff.mp oq
      rw [Nat.cast_one, one_mul]
      exact Int.odd_iff.mpr (by omega)
    have slope : Odd (n : ℤ) := by exact_mod_cast odd
    have red := Int.odd_iff.mp (slope.mul onset)
    exact Int.odd_iff.mpr (by omega)

private theorem HalfRun.primitive (path : HalfRun n i p q) (odd : Odd n) (oq : Odd q) :
    IsCoprime p q := by
  obtain ⟨-, u, v, bezout⟩ := path.weight odd
  have two : IsCoprime (2 : ℤ) q := by
    obtain ⟨r, hr⟩ := oq
    exact ⟨-r, 1, by rw [hr]; ring⟩
  have four : IsCoprime (4 : ℤ) q := two.pow_left (m := 2)
  obtain ⟨a, b, combo⟩ := four.pow_left (m := i)
  refine ⟨a*u, a*v+b, ?_⟩
  linear_combination a*bezout + combo

private theorem HalfRun.append (past : HalfRun n i p q) (tail : Run n p q x y) :
    ∃ j : ℕ, ∃ d : ℤ, d ≠ 0 ∧ HalfRun n j (d*x) (d*y) := by
  induction tail with
  | start => exact ⟨i, 1, one_ne_zero, by simpa using past⟩
  | shift _ ih =>
    obtain ⟨j, d, hd, word⟩ := ih
    refine ⟨j+1, 2*d, mul_ne_zero (by decide) hd, ?_⟩
    convert word.pay 2 using 1
    · push_cast
      ring
    · ring
  | bend _ ih =>
    obtain ⟨j, d, hd, word⟩ := ih
    exact ⟨j, d, hd, by rw [mul_sub, mul_left_comm d (n : ℤ)]; exact word.bend⟩

/-- With unit denominators no multiplier other than sign is needed. -/
theorem unitHit (sieve : SquareSieve) (slope : 1 < n) {r : ℕ}
    (prim : IsCoprime p q) (live : 0 < r) (unit : IsCoprime (r : ℤ) (n : ℤ))
    (tag : q ≡ r [ZMOD (n : ℤ)]) : Hit n p q 1 r := by
  let l : Lane := ⟨n, 1, slope, by decide, by rw [Nat.cast_one]; exact isCoprime_one_right⟩
  have clock : l.Dial 1 := ⟨by simp [l, Int.ModEq], by simp [l, Int.ModEq]⟩
  have right : l.Station 1 r := ⟨live, by simpa [l, Lane.n] using unit, by simp [l, Int.ModEq],
    isCoprime_one_left⟩
  have free := coprimeOfMod tag.symm unit
  have nz : q ≠ 0 := by
    intro zero
    have bad := Int.isUnit_iff.mp (free.symm.isUnit_of_dvd (zero ▸ dvd_zero _))
    omega
  have above {a b : ℤ} (bpos : 0 < b) (apr : IsCoprime a b) (bu : IsCoprime b (n : ℤ))
      (color : b ≡ r [ZMOD (n : ℤ)] ∨ b ≡ -(r : ℤ) [ZMOD (n : ℤ)]) :
      Hit n a b 1 r := by
    have cast := Int.toNat_of_nonneg bpos.le
    have start : l.Station a b.toNat :=
      ⟨by omega, by simpa [l, Lane.n, cast] using bu,
        by simp [l, Int.ModEq], by simpa [cast] using apr⟩
    have chosen : (r : ℤ) ≡ (↑(1 : ℕ) : ℤ)^0*b.toNat [ZMOD (l.n : ℤ)] ∨
        (r : ℤ) ≡ -(↑(1 : ℕ) : ℤ)^0*b.toNat [ZMOD (l.n : ℤ)] := by
      rcases color with pos | neg
      · exact .inl (by simpa [l, Lane.n, cast] using pos.symm)
      · exact .inr (by simpa [l, Lane.n, cast] using neg.neg.symm)
    simpa [l, Lane.n, cast] using Lane.stationary sieve start right clock 0 chosen
  rcases lt_or_gt_of_ne nz with neg | pos
  · obtain ⟨d, hd, word⟩ := above (neg_pos.mpr neg) prim.neg_left.neg_right free.neg_left
      (.inr tag.neg)
    exact ⟨-d, neg_ne_zero.mpr hd, by simpa using word.scale (-1)⟩
  · exact above pos prim free (.inl tag)

/-- Every target in the exponential lower bound is actually reachable. -/
theorem farHit (sieve : SquareSieve) (k : ℕ) :
    ∃ i : ℕ, Stint (3^(k+1)) (far k) i := by
  have odd := oddSlope (k+1)
  obtain ⟨p, q, first, oq⟩ := renew odd (3^k/2)
  obtain ⟨rp, -, unit, value⟩ := far_spec k
  have tag := (first.weight odd).1.trans value.symm
  have slope : 1 < 3^(k+1) := one_lt_pow₀ (by decide) (Nat.succ_ne_zero _)
  obtain ⟨d, hd, tail⟩ := unitHit sieve slope (first.primitive odd oq) rp unit tag
  obtain ⟨i, e, he, word⟩ := first.append tail
  exact ⟨i, e*d, mul_ne_zero he hd, by simpa only [mul_one, mul_assoc] using word⟩

end MatrixMortality.Transit
