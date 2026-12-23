import MatrixMortality.SliceSaturation
import Mathlib.Data.Nat.Factorization.Induction

/-!
# Factoring the displacement from a unit

A punctured congruence class contains enough divisors for every
fixed residue requirement, without any square dividing the entry.
-/

namespace MatrixMortality.PowerSlice

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup ModularGroup
open scoped MatrixGroups

open Filter

variable {N : ℕ} {a C d e f h q : ℤ}

/-- Only moduli coprime to N may be used. -/
def nearUnit (N : ℕ) (h : ℤ) : Filter ℤ where
  sets := {s | ∃ M : ℤ, IsCoprime M (N : ℤ) ∧ ∀ q : ℤ, h < q → M ∣ q-h → q ∈ s}
  univ_sets := ⟨1, isCoprime_one_left, fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨M, clean, hit⟩ le
    exact ⟨M, clean, fun q pos fee => le (hit q pos fee)⟩
  inter_sets := by
    rintro _ _ ⟨M, cm, left⟩ ⟨K, ck, right⟩
    exact ⟨M*K, cm.mul_left ck, fun q pos fee =>
      ⟨left q pos ((dvd_mul_right ..).trans fee), right q pos ((dvd_mul_left ..).trans fee)⟩⟩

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

private theorem chooseDivisor (level : 1 < N) (nz : a ≠ 0)
    (clean : IsCoprime a (N : ℤ)) (good : IsCoprime f (N : ℤ))
    (unit : IsCoprime q (N : ℤ)) (cop : IsCoprime (q*C) a) (free : IsCoprime a e) :
    ∃ m : ℕ, m < a.natAbs*N ∧ IsCoprime (m : ℤ) (N : ℤ) ∧
      e*m ≡ q*C [ZMOD a] ∧ q^2*m ≡ f [ZMOD (N : ℤ)] := by
  obtain ⟨x, ex, _⟩ := aimUnit free.symm cop
  obtain ⟨y, qy, yn⟩ := aimUnit (unit.pow_left (m := 2)) good
  obtain ⟨z, za, zn⟩ := crt clean x y
  let K := (a.natAbs : ℤ)*N
  have kp : 0 < K := mul_pos (by have := Int.natAbs_pos.mpr nz; omega) (by omega)
  let m := (z % K).toNat
  have tag : (m : ℤ) ≡ z [ZMOD K] := by
    unfold Int.ModEq m
    rw [Int.toNat_of_nonneg (Int.emod_nonneg z kp.ne'), Int.emod_emod]
  have small : m < a.natAbs*N := by
    have h := Int.emod_lt_of_pos z kp
    have size : K = ((a.natAbs*N : ℕ) : ℤ) := by simp [K]
    unfold m
    omega
  have ax := (tag.of_dvd (show a ∣ K from dvd_mul_of_dvd_left
    (Int.dvd_natAbs.mpr (dvd_refl _)) _)).trans za
  have byN := (tag.of_mul_left _).trans zn
  exact ⟨m, small, coprimeOfMod byN.symm yn, (ax.mul_left _).trans ex,
    (byN.mul_left _).trans qy⟩

/-- In a fixed punctured neighborhood of h, the displacement splits
with complementary residues at a and N. -/
theorem splitShift (level : 1 < N) (sign : h*h = 1)
    (one : a ≡ 1 [ZMOD (N : ℤ)]) (prim : IsCoprime a C) :
    ∀ᶠ q in nearUnit N h, IsCoprime q (N : ℤ) →
      ∃ u z : ℤ, q-h = u*a*z ∧ z ≡ q*C [ZMOD a] ∧ u ≡ q^2 [ZMOD (N : ℤ)] := by
  have clean := coprimeOfMod one.symm isCoprime_one_left
  have nz : a ≠ 0 := by
    intro eq
    have bad := Int.isUnit_iff.mp (clean.symm.isUnit_of_dvd (eq ▸ dvd_zero _))
    omega
  have pack : ∀ᶠ q in nearUnit N h, ∀ m ∈ Finset.range (a.natAbs*N),
      IsCoprime (m : ℤ) (N : ℤ) → a*m ∣ q-h := by
    refine (eventually_all_finset _).mpr ?_
    intro m _
    by_cases mc : IsCoprime (m : ℤ) (N : ℤ)
    · exact ⟨a*m, clean.mul_left mc, fun _ _ fee _ => fee⟩
    · exact Eventually.of_forall fun _ yes => (mc yes).elim
  have seed : ∀ᶠ q in nearUnit N h, h < q ∧ a ∣ q-h :=
    ⟨a, clean, fun _ pos fee => ⟨pos, fee⟩⟩
  refine (seed.and pack).mono ?_
  rintro q ⟨⟨pos, aq⟩, all⟩ unit
  have atA := Int.modEq_iff_dvd.mpr aq
  have hu : IsCoprime h a := ⟨h, 0, by simpa using sign⟩
  have cop := (coprimeOfMod atA hu).mul_left prim.symm
  obtain ⟨e, f, raw, good, clear⟩ := factorAway N (q-h).toNat (by omega)
  have fee : q-h = e*f := by simpa [Int.toNat_of_nonneg (by omega : 0 ≤ q-h)] using raw
  obtain ⟨m, small, mc, ex, qy⟩ := chooseDivisor level nz clean good unit cop (clear _ clean)
  have div := all m (Finset.mem_range.mpr small) mc
  rw [fee] at div
  obtain ⟨u, eq⟩ := (clear _ (clean.mul_left mc)).dvd_of_dvd_mul_left div
  refine ⟨u, e*m, by rw [fee, eq]; ring, ex, cancelMod mc ?_⟩
  calc
    (m : ℤ)*u ≡ a*(m*u) [ZMOD (N : ℤ)] := by simpa using (one.mul_right ((m : ℤ)*u)).symm
    _ = f := by rw [eq, mul_assoc]
    _ ≡ (m : ℤ)*q^2 [ZMOD (N : ℤ)] := by rw [mul_comm]; exact qy.symm

end MatrixMortality.PowerSlice
