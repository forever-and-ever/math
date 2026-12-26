import MatrixMortality.SliceSaturation
import Mathlib.Data.Nat.Factorization.Induction

/-!
# Distinct prime divisors of a displacement

After one prescribed prime divides q−h, we ask for one further
prime divisor in each unit class of a fixed modulus. The part of
q−h lying over the level is allowed to vary without restriction.
-/

namespace MatrixMortality.PowerSlice

open Filter

variable {N : ℕ} {a C e f h q : ℤ} {P : Set ℕ}

/-- The primes available to the construction meet every reduced progression. -/
def Rich (P : Set ℕ) : Prop :=
  ∀ {k x : ℤ}, k ≠ 0 → IsCoprime x k → ∀ B : ℕ,
    ∃ p ∈ P, B < p ∧ Nat.Prime p ∧ (p : ℤ) ≡ x [ZMOD k]

theorem richAbove (B : ℕ) : Rich {p | B < p} := by
  intro k x nz cop b
  have unit := cop.of_isCoprime_of_dvd_right (Int.natAbs_dvd.mpr (dvd_refl k))
  obtain ⟨p, big, prime, mod⟩ := Nat.forall_exists_prime_gt_and_zmodEq
    (B+b) (Int.natAbs_ne_zero.mpr nz) unit
  exact ⟨p, show B < p by omega, by omega, prime, mod.of_dvd (Int.dvd_natAbs.mpr (dvd_refl _))⟩

/-- Only first powers of primes from P may be prescribed. -/
def puncture (P : Set ℕ) (h : ℤ) : Filter ℤ where
  sets := {s | ∃ R : Finset ℕ, (∀ p ∈ R, p ∈ P ∧ p.Prime) ∧
    ∀ q : ℤ, q ≠ h → (∀ p ∈ R, (p : ℤ) ∣ q-h) → q ∈ s}
  univ_sets := ⟨∅, by simp, fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨R, clean, hit⟩ le
    exact ⟨R, clean, fun q nz fee => le (hit q nz fee)⟩
  inter_sets := by
    rintro _ _ ⟨R, cr, left⟩ ⟨K, ck, right⟩
    exact ⟨R ∪ K, fun p hp => (Finset.mem_union.mp hp).elim (cr p) (ck p), fun q nz fee =>
      ⟨left q nz (fun p hp => fee p (Finset.mem_union_left _ hp)),
        right q nz (fun p hp => fee p (Finset.mem_union_right _ hp))⟩⟩

private theorem allResidues (rich : Rich P) {k : ℤ} (nz : k ≠ 0) :
    ∀ᶠ q in puncture P h, ∀ x : ℤ, IsCoprime x k →
      ∃ m : ℤ, m ∣ q-h ∧ m ≡ x [ZMOD k] := by
  have pack : ∀ᶠ q in puncture P h, ∀ i ∈ Finset.range k.natAbs, IsCoprime (i : ℤ) k →
      ∃ m : ℤ, m ∣ q-h ∧ m ≡ i [ZMOD k] := by
    refine (eventually_all_finset _).mpr ?_
    intro i _
    by_cases unit : IsCoprime (i : ℤ) k
    · obtain ⟨p, hp, _, prime, mod⟩ := rich nz unit 0
      exact ⟨{p}, by simp [hp, prime], fun q _ fee _ => ⟨p, fee p (by simp), mod⟩⟩
    · exact Eventually.of_forall fun _ yes => (unit yes).elim
  refine pack.mono ?_
  intro q full x unit
  let i := (x % (k.natAbs : ℤ)).toNat
  have pos : 0 < (k.natAbs : ℤ) := by exact_mod_cast Int.natAbs_pos.mpr nz
  have small : i < k.natAbs := by
    have := Int.emod_lt_of_pos x pos
    unfold i
    omega
  have same : (i : ℤ) ≡ x [ZMOD (k.natAbs : ℤ)] := by
    unfold i Int.ModEq
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne'), Int.emod_emod]
  have clean := same.of_dvd (Int.dvd_natAbs.mpr (dvd_refl _))
  obtain ⟨m, div, hit⟩ := full i (Finset.mem_range.mpr small) (coprimeOfMod clean.symm unit)
  exact ⟨m, div, hit.trans clean⟩

private theorem factorAway (N n : ℕ) (pos : 0 < n) :
    ∃ e f : ℤ, (n : ℤ) = e*f ∧ IsCoprime f (N : ℤ) ∧
      ∀ x : ℤ, IsCoprime x (N : ℤ) → IsCoprime x e := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one => exact ⟨1, 1, by simp, isCoprime_one_left, fun _ _ => isCoprime_one_right⟩
  | prime p hp =>
    by_cases div : p ∣ N
    · exact ⟨p, 1, by simp, isCoprime_one_left, fun _ unit =>
        unit.of_isCoprime_of_dvd_right (by exact_mod_cast div)⟩
    · exact ⟨1, p, by simp, by simpa using hp.coprime_iff_not_dvd.mpr div,
        fun _ _ => isCoprime_one_right⟩
  | mul m n ih jh =>
    obtain ⟨e, f, l, good, free⟩ := ih (Nat.pos_of_mul_pos_right pos)
    obtain ⟨u, v, r, live, turn⟩ := jh (Nat.pos_of_mul_pos_left pos)
    exact ⟨e*u, f*v, by rw [Nat.cast_mul, l, r]; ring, good.mul_left live,
      fun x unit => (free x unit).mul_right (turn x unit)⟩

private theorem aimUnit {x y n : ℤ} (left : IsCoprime x n) (right : IsCoprime y n) :
    ∃ m : ℤ, x*m ≡ y [ZMOD n] ∧ IsCoprime m n := by
  obtain ⟨i, j, eq⟩ := left
  have step : x*(i*y) ≡ y [ZMOD n] := by
    refine Int.modEq_iff_add_fac.mpr ⟨j*y, ?_⟩
    linear_combination -y * eq
  exact ⟨i*y, step, (coprimeOfMod step.symm right).of_mul_left_right⟩

private theorem chooseClass (unit : IsCoprime q (N : ℤ)) (one : a ≡ 1 [ZMOD (N : ℤ)])
    (mark : q*C ≡ -1 [ZMOD (N : ℤ)]) (fee : q-h = e*f) (good : IsCoprime f (N : ℤ))
    (free : IsCoprime e (a*h)) (ah : IsCoprime a h) (cop : IsCoprime a C) :
    ∃ x : ℤ, IsCoprime x ((N : ℤ)*(a*h)) ∧
      e*x ≡ a+C*h [ZMOD (N : ℤ)*(a*h)] ∧ q*x ≡ f [ZMOD (N : ℤ)] := by
  obtain ⟨y, qy, live⟩ := aimUnit unit good
  have tag : e*y ≡ a+C*h [ZMOD (N : ℤ)] := by
    refine cancelMod unit ?_
    calc
      q*(e*y) = e*(q*y) := by ring
      _ ≡ e*f [ZMOD (N : ℤ)] := qy.mul_left _
      _ = q*1+(-1)*h := by rw [← fee]; ring
      _ ≡ q*a+q*C*h [ZMOD (N : ℤ)] := (one.symm.mul_left q).add (mark.symm.mul_right h)
      _ = q*(a+C*h) := by ring
  obtain ⟨r, hr⟩ := Int.modEq_iff_add_fac.mp tag
  obtain ⟨i, j, inv⟩ := free
  let x := y+(N : ℤ)*(i*r)
  have low : y ≡ x [ZMOD (N : ℤ)] := Int.modEq_iff_add_fac.mpr ⟨i*r, rfl⟩
  have aim : e*x ≡ a+C*h [ZMOD (N : ℤ)*(a*h)] := by
    refine Int.modEq_iff_add_fac.mpr ⟨j*r, ?_⟩
    unfold x
    linear_combination hr - (N : ℤ)*r*inv
  have clean : IsCoprime (a+C*h) (a*h) := by
    refine IsCoprime.mul_right ?_ (ah.add_mul_right_left C)
    simpa [add_comm] using (cop.symm.mul_left ah.symm).add_mul_left_left 1
  have high := (coprimeOfMod (aim.of_mul_left _).symm clean).of_mul_left_right
  exact ⟨x, (coprimeOfMod low live).mul_right high, aim, (low.symm.mul_left _).trans qy⟩

/-- For a fixed prime a, factor q−h on a finite set of prime tests.
The two congruences will place a shear before the quarter turn. -/
theorem splitShift (rich : Rich P) (level : 1 < N) (nz : h ≠ 0) {p : ℕ}
    (hp : p ∈ P) (prime : p.Prime) (ah : IsCoprime (p : ℤ) h)
    (one : (p : ℤ) ≡ 1 [ZMOD (N : ℤ)]) (cop : IsCoprime (p : ℤ) C) :
    ∀ᶠ q in puncture P h, IsCoprime q (N : ℤ) → q*C ≡ -1 [ZMOD (N : ℤ)] →
      ∃ u z : ℤ, q-h = u*p*z ∧ z ≡ (p : ℤ)+C*h [ZMOD (N : ℤ)*(p*h)] ∧
        u ≡ q [ZMOD (N : ℤ)] := by
  have clean := coprimeOfMod one.symm isCoprime_one_left
  have seed : ∀ᶠ q in puncture P h, q ≠ h ∧ (p : ℤ) ∣ q-h :=
    ⟨{p}, by simp [hp, prime], fun q diff fee => ⟨diff, fee p (by simp)⟩⟩
  have kp : (N : ℤ)*(p*h) ≠ 0 :=
    mul_ne_zero (by omega) (mul_ne_zero (by exact_mod_cast prime.ne_zero) nz)
  refine (seed.and (allResidues rich kp)).mono ?_
  rintro q ⟨⟨diff, pq⟩, full⟩ unit mark
  obtain ⟨e, f, raw, good, clear⟩ := factorAway N (q-h).natAbs
    (Int.natAbs_pos.mpr (sub_ne_zero.mpr diff))
  obtain ⟨f, fee, live⟩ : ∃ f : ℤ, q-h = e*f ∧ IsCoprime f (N : ℤ) := by
    rcases le_total 0 (q-h) with pos | neg
    · exact ⟨f, by rw [← raw, Int.natCast_natAbs, abs_of_nonneg pos], good⟩
    · exact ⟨-f, by rw [mul_neg, ← raw, Int.natCast_natAbs, abs_of_nonpos neg, neg_neg],
        good.neg_left⟩
  have he : IsCoprime h e :=
    coprimeOfMod (Int.modEq_iff_dvd.mpr (show e ∣ h-q by
      rw [← neg_sub, fee]
      exact dvd_neg.mpr (dvd_mul_right ..))) (clear _ unit)
  have free := ((clear _ clean).mul_left he).symm
  obtain ⟨x, cx, aim, qx⟩ := chooseClass unit one mark fee live free ah cop
  obtain ⟨m, div, hit⟩ := full x cx
  have cm := coprimeOfMod hit.symm cx
  have mn := cm.of_mul_right_left
  have pm := cm.of_mul_right_right.of_mul_right_left.symm
  have cost := pm.mul_dvd pq div
  obtain ⟨u, eq⟩ := (clear _ (clean.mul_left mn)).dvd_of_dvd_mul_left
    (show (p : ℤ)*m ∣ e*f by rwa [← fee])
  refine ⟨u, e*m, by rw [fee, eq]; ring, (hit.mul_left _).trans aim, cancelMod mn ?_⟩
  calc
    m*u ≡ (p : ℤ)*(m*u) [ZMOD (N : ℤ)] := by simpa using (one.mul_right (m*u)).symm
    _ = f := by rw [eq, mul_assoc]
    _ ≡ q*m [ZMOD (N : ℤ)] := qx.symm.trans (hit.symm.of_mul_right _ |>.mul_left q)
    _ = m*q := mul_comm _ _

end MatrixMortality.PowerSlice
