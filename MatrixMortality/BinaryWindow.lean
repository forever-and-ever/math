import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Tactic.Ring

/-!
# A short list of windows for doubling at odd denominator

The windows detect the binary patterns 110, 00100 or 0010100, and
010101. Instead of digit expansions we use the extreme residues.
-/

namespace MatrixMortality.Binary

/-- Doubling any nonnegative number of times, modulo q. -/
def Orbit (q x y : ℤ) : Prop := ∃ k : ℕ, 2 ^ k * x ≡ y [ZMOD q]

variable {q x y t : ℤ}

private theorem lap (pos : 0 < q) (odd : Odd q) (n : ℕ) :
    ∃ j : ℕ, n ≤ j ∧ (2 : ℤ) ^ j ≡ 1 [ZMOD q] := by
  have par := Int.odd_iff.mp odd
  have cop : Nat.Coprime 2 q.toNat :=
    Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
  have live := Nat.totient_pos.mpr (show 0 < q.toNat by omega)
  refine ⟨q.toNat.totient * n, Nat.le_mul_of_pos_left n live, ?_⟩
  have cast := Int.natCast_modEq_iff.mpr ((Nat.ModEq.pow_totient cop).pow n)
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, one_pow, ← pow_mul,
    Int.toNat_of_nonneg pos.le] using cast

theorem Orbit.late (h : Orbit q x y) (pos : 0 < q) (odd : Odd q) (n : ℕ) :
    ∃ k : ℕ, n ≤ k ∧ 2 ^ k * x ≡ y [ZMOD q] := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj, period⟩ := lap pos odd n
  refine ⟨j+i, by omega, ?_⟩
  rw [pow_add, mul_assoc]
  exact (period.mul_right (2 ^ i * x)).trans (by simpa only [one_mul] using hi)

theorem Orbit.reverse (h : Orbit q x y) (pos : 0 < q) (odd : Odd q) :
    Orbit q y x := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj, period⟩ := lap pos odd i
  refine ⟨j-i, (hi.symm.mul_left (2 ^ (j-i))).trans ?_⟩
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
  simpa only [one_mul] using period.mul_right x

theorem Orbit.neg (h : Orbit q x y) : Orbit q (-x) (-y) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by simpa only [mul_neg] using hk.neg⟩

theorem Orbit.change (h : Orbit q x y) (eq : y ≡ t [ZMOD q]) : Orbit q x t := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, hk.trans eq⟩

theorem Orbit.times (h : Orbit q x y) (i : ℕ) : Orbit q x (2 ^ i * y) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨i+k, by rw [pow_add, mul_assoc]; exact hk.mul_left _⟩

private theorem twice (h : Orbit q x t) : Orbit q x (2*t) := by
  simpa only [pow_one] using h.times 1

private theorem wrap (h : Orbit q x t) : Orbit q x (2*t-q) :=
  (twice h).change (Int.modEq_iff_dvd.mpr (by
    rw [show 2*t-q-2*t = -q by omega]
    exact ⟨-1, by ring⟩))

/-- Three disjoint open windows, scaled by the denominator. -/
def Window (q t : ℤ) : Prop :=
  (3*q < 4*t ∧ 8*t < 7*q) ∨ (q < 8*t ∧ 128*t < 21*q) ∨
    (21*q < 64*t ∧ 32*t < 11*q)

private def Live (q x t : ℤ) : Prop := Orbit q x t ∧ 0 < t ∧ t < q

private theorem upper (odd : Odd q) (no : ∀ t, Orbit q x t → ¬Window q t)
    (live : Live q x t) : 3*t ≤ 2*q := by
  have par := Int.odd_iff.mp odd
  have cut (s : ℤ) (hs : Live q x s) : 4*s < 3*q := by
    by_contra h
    let P (y : ℤ) := Live q x y ∧ 3*q ≤ 4*y
    obtain ⟨m, ⟨⟨hm, h₀, hq⟩, high⟩, least⟩ :=
      Int.exists_least_of_bdd (P := P) ⟨0, fun _ hy => hy.1.2.1.le⟩
        ⟨s, hs, by omega⟩
    have cap : 7*q < 8*m := by
      have miss : ¬(3*q < 4*m ∧ 8*m < 7*q) := fun hit => no m hm (.inl hit)
      omega
    have min := least (2*m-q) ⟨⟨wrap hm, by omega, by omega⟩, by omega⟩
    omega
  obtain ⟨M, hM, greatest⟩ :=
    Int.exists_greatest_of_bdd (P := Live q x)
      ⟨q, fun _ hy => hy.2.2.le⟩ ⟨t, live⟩
  have cap := cut M hM
  have sub := greatest t live
  by_contra h
  obtain ⟨orbit, h₀, hq⟩ := hM
  have max := greatest (2*(2*M-q)) ⟨twice (wrap orbit), by omega, by omega⟩
  omega

/-- Every nonzero orbit meets one of the windows, even without
a coprimality hypothesis on the numerator. -/
theorem window (pos : 0 < q) (odd : Odd q) (nz : ¬q ∣ x) :
    ∃ t, Orbit q x t ∧ Window q t := by
  have par := Int.odd_iff.mp odd
  have start : Live q x (x % q) := by
    have nonneg := Int.emod_nonneg x pos.ne'
    have ne := mt Int.dvd_iff_emod_eq_zero.mpr nz
    exact ⟨⟨0, by simp [Int.ModEq]⟩, by omega, Int.emod_lt_of_pos x pos⟩
  by_contra miss
  have no : ∀ s, Orbit q x s → ¬Window q s := fun s h win => miss ⟨s, h, win⟩
  have floor (s : ℤ) (hs : Live q x s) : q < 4*s := by
    by_contra low
    let P (y : ℤ) := Live q x y ∧ 4*y ≤ q
    obtain ⟨m, ⟨⟨hm, h₀, hq⟩, bound⟩, greatest⟩ :=
      Int.exists_greatest_of_bdd (P := P)
        ⟨q, fun _ hy => hy.1.2.2.le⟩ ⟨s, hs, by omega⟩
    have base : q < 8*m := by
      by_contra small
      have max := greatest (2*m) ⟨⟨twice hm, by omega, by omega⟩, by omega⟩
      omega
    have cap := upper odd no ⟨twice (twice hm), by omega, by omega⟩
    have left : 21*q < 128*m := by
      have skip : ¬(q < 8*m ∧ 128*m < 21*q) := fun h => no m hm (.inr (.inl h))
      omega
    exact no (2*m) (twice hm) (.inr (.inr ⟨by omega, by omega⟩))
  obtain ⟨m, hm, least⟩ := Int.exists_least_of_bdd (P := Live q x)
    ⟨0, fun _ hy => hy.2.1.le⟩ ⟨_, start⟩
  have base := floor m hm
  obtain ⟨orbit, h₀, hq⟩ := hm
  have half : 2*m < q := by
    by_contra high
    have min := least (2*m-q) ⟨wrap orbit, by omega, by omega⟩
    omega
  have cap := upper odd no ⟨twice orbit, by omega, half⟩
  have min := least (2*(2*m)-q) ⟨wrap (twice orbit), by omega, by omega⟩
  exact no m orbit (.inr (.inr ⟨by omega, by omega⟩))

end MatrixMortality.Binary
