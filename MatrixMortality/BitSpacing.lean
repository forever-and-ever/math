import Mathlib.Data.Int.GCD
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Find
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Skipping bad scales

A rational approximation of small height can obstruct separation
at several successive resolutions. At the first multiple where
it stops, a new approximation cannot yet take its place.
-/

namespace MatrixMortality.BitSpacing

/-- No fraction of bit size t with odd denominator agrees to m bits. -/
def Clear (u : ℤ) (t m : ℕ) : Prop :=
  ∀ p q : ℤ, |p| < 2^t → |q| < 2^t → IsCoprime 2 q → ¬ 2^m ∣ u*q-p

private theorem equal {u p q r s : ℤ} {t v m : ℕ}
    (hp : |p| < 2^t) (hq : |q| < 2^t) (hr : |r| < 2^v) (hs : |s| < 2^v)
    (room : t+v+1 ≤ m) (a : 2^m ∣ u*q-p) (b : 2^m ∣ u*s-r) :
    p*s = q*r := by
  have height : |p*s-q*r| < 2^m := by
    refine (abs_sub _ _).trans_lt ?_
    rw [abs_mul, abs_mul]
    have first := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hp.le hs (abs_nonneg _) (by positivity)
    have second := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hq.le hr (abs_nonneg _) (by positivity)
    refine (add_lt_add first second).trans_le ?_
    rw [← pow_add, ← mul_two, ← pow_succ]
    exact pow_le_pow_right₀ (by decide) room
  have factor : p*s-q*r = (u*s-r)*q - (u*q-p)*s := by ring
  have shared : 2^m ∣ p*s-q*r :=
    factor.symm ▸ dvd_sub (dvd_mul_of_dvd_left b q) (dvd_mul_of_dvd_left a s)
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd shared height)

/-- A bound on approximation for size t guarantees a clear
multiple, without any approximation bound for larger sizes. -/
theorem skip {u : ℤ} {t L : ℕ} (pos : 0 < t) (live : 0 < L)
    (stop : Clear u t (4*(L*t))) :
    ∃ k, 0 < k ∧ k ≤ L ∧ Clear u (k*t) (4*(k*t)) := by
  by_cases ready : Clear u t (4*t)
  · exact ⟨1, by decide, live, by simpa only [one_mul] using ready⟩
  obtain ⟨p,q,hp,hq,odd,early⟩ : ∃ p q : ℤ,
      |p| < 2^t ∧ |q| < 2^t ∧ IsCoprime 2 q ∧ 2^(4*t) ∣ u*q-p := by
    unfold Clear at ready
    push Not at ready
    exact ready
  let misses (k : ℕ) : Prop := ¬ (2:ℤ)^(4*(k*t)) ∣ u*q-p
  have bound : ∃ k, misses k := ⟨L, stop p q hp hq odd⟩
  classical
  let k := Nat.find bound
  have last : misses k := Nat.find_spec bound
  have two : 2 ≤ k := by
    by_contra! small
    exact last (dvd_trans (pow_dvd_pow 2 (show 4*(k*t) ≤ 4*t by
      have := Nat.mul_le_mul_right t (show k ≤ 1 by omega)
      omega)) early)
  refine ⟨k, by omega, Nat.find_min' bound (show misses L from stop p q hp hq odd), ?_⟩
  intro r s hr hs unit close
  have before : (2:ℤ)^(4*((k-1)*t)) ∣ u*q-p :=
    of_not_not (Nat.find_min bound (show k-1 < k by omega))
  have room : t + k*t + 1 ≤ 4*((k-1)*t) := by
    have := Nat.mul_le_mul_right t two
    rw [Nat.sub_mul, one_mul]
    omega
  have also : (2:ℤ)^(4*((k-1)*t)) ∣ u*s-r :=
    dvd_trans (pow_dvd_pow 2
      (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right t (Nat.sub_le k 1)))) close
  have eq := equal hp hq hr hs room before also
  have same : (u*q-p)*s = (u*s-r)*q := by
    rw [sub_mul, sub_mul, eq, mul_comm r]
    ring
  exact last (unit.pow_left.dvd_of_dvd_mul_right
    (same.symm ▸ dvd_mul_of_dvd_left close q))

/-- A fractional entropy drop at clear scales can be iterated on
multiples. The height bound is needed only up to the stated horizon. -/
theorem decay {u : ℤ} {f : ℕ → ℝ} {r δ : ℝ} {B D L n : ℕ}
    (hb : 0 < B) (hd : 0 < D) (hl : 0 < L) (hn : 0 < n)
    (hr : 0 ≤ r) (mono : ∀ m ≥ n, ∀ k > 0, f (k*m) ≤ f m)
    (step : ∀ m ≥ n, Clear u (B*m) (4*(B*m)) → δ < f m → f (D*m) ≤ r*f m)
    (l : ℕ) (stop : ∀ m ∈ Set.Icc n ((D*L)^l*n), Clear u (B*m) (4*(L*(B*m)))) :
    ∃ m ∈ Set.Icc n ((D*L)^l*n), f m ≤ δ ∨ f m ≤ r^l*f n := by
  induction l with
  | zero => exact ⟨n, by simp, Or.inr (by simp)⟩
  | succ l ih =>
    have room : (D*L)^l*n ≤ (D*L)^(l+1)*n :=
      Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by positivity) (Nat.le_succ l))
    have extend : Set.Icc n ((D*L)^l*n) ⊆ Set.Icc n ((D*L)^(l+1)*n) :=
      fun _ h => ⟨h.1, h.2.trans room⟩
    obtain ⟨m,hit,low⟩ := ih fun m h => stop m (extend h)
    have start := hit.1
    have last := hit.2
    by_cases done : f m ≤ δ
    · exact ⟨m, extend hit, Or.inl done⟩
    obtain ⟨k,hk,short,clear⟩ := skip (Nat.mul_pos hb (hn.trans_le start)) hl (stop m (extend hit))
    have first := start.trans (Nat.le_mul_of_pos_left m hk)
    have limit : D*(k*m) ≤ (D*L)^(l+1)*n := by
      rw [pow_succ', mul_assoc, mul_assoc D]
      exact Nat.mul_le_mul_left D (Nat.mul_le_mul short last)
    by_cases enough : f (k*m) ≤ δ
    · have cut := (Nat.le_mul_of_pos_left (k*m) hd).trans limit
      exact ⟨k*m, ⟨first, cut⟩, Or.inl enough⟩
    refine ⟨D*(k*m), ⟨first.trans (Nat.le_mul_of_pos_left _ hd), limit⟩, Or.inr ?_⟩
    have ok := step (k*m) first (by rw [mul_left_comm B]; exact clear) (lt_of_not_ge enough)
    have small := (mono m start k hk).trans (low.resolve_left done)
    rw [pow_succ', mul_assoc]
    exact ok.trans (mul_le_mul_of_nonneg_left small hr)

end MatrixMortality.BitSpacing
