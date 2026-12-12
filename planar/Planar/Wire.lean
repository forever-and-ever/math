import Planar.Pipe

/-! # A signal of gain s on the line sA/(PB) -/

namespace Planar.Sieve
open Mortality Compiler Tape

/-- Homogeneous coordinates immediately after a pulse cut. -/
def ray (s A B : Int) := integerVector (s*A) (P*B)

theorem ray_nonzero (s A : Int) {B : Int} (unit : ¬P ∣ B) : (ray s A B).Nonzero := by
  right
  have nz : B ≠ 0 := fun h => unit (h ▸ dvd_zero P)
  change ((P*B : Int) : Rat) ≠ 0
  exact_mod_cast mul_ne_zero (by decide : P ≠ 0) nz

namespace Pipe

/-- Change gain from c to s and add h times the numerator to the denominator. -/
def port (c s h : Int) (hc : ¬P ∣ c) (hs : ¬P ∣ s) : Pipe :=
  change s 0 h c hs hc

theorem port_act {c s h : Int} (hc : ¬P ∣ c) (hs : ¬P ∣ s) (A B : Int) :
    SameLine ((port c s h hc hs).act (ray c A B)) (ray s A (B+h*A)) := by
  have nz : c ≠ 0 := fun e => hc (e ▸ dvd_zero P)
  rw [port,ray,change_act,ray]
  exact scaled nz (by ring) (by ring)

private theorem cut_zero (a b : Int) :
    SameLine ((cut 0).act (ray 1 (P*a) b)) (ray 1 a b) := by
  rw [ray,cut_act,ray]
  exact scaled (s := P) (by decide) (by ring) rfl

/-- Fixed-length zero deletion. -/
def drain : Nat → Pipe
  | 0 => change 1 0 0 1 (by decide) (by decide)
  | k+1 => (cut 0).chain (drain k)

theorem drain_zero (v : Vec2) : (drain 0).act v = v := by
  simp [drain, act, change, IntMatrix2.cast, Matrix2.apply]

theorem drain_act (k : Nat) (A B : Int) :
    SameLine ((drain k).act (ray 1 (P^k*A) B)) (ray 1 A B) := by
  induction k with
  | zero => simp only [pow_zero, one_mul, drain_zero]; exact .refl _
  | succ k ih =>
    rw [pow_succ', mul_assoc, drain]
    exact follow (cut_zero _ _) ih

theorem drain_dvd {k : Nat} {x y : Int} (hy : ¬P ∣ y)
    (live : LocalAt codingPrime ((drain k).act (ray 1 x y))) : P^(k+1) ∣ x := by
  have visible {v : Int} (localRay : LocalAt codingPrime (ray 1 v y)) : P ∣ v := by
    have imp : LocalAt codingPrime ((cut 0).act (integerVector v y)) := by
      simpa [cut_act,ray] using localRay
    have hit := (deletion_local_iff_dvd codingPrime_isPrime 0 (local_integerVector
      (numerator := v) hy).1 hy (.refl _)).mp imp
    simpa using hit
  induction k generalizing x with
  | zero =>
    rw [drain_zero] at live
    simpa only [Nat.zero_add,pow_one] using visible live
  | succ k ih =>
    have nz := ray_nonzero 1 x hy
    obtain ⟨z,rfl⟩ := visible ((drain (k+1)).back nz live)
    rw [drain,chain_act] at live
    have eq := (drain k).congruent (cut_zero z y)
    have next := LocalAt.of_sameLine live ((drain k).nz (ray_nonzero 1 z hy)) eq.symm
    rw [pow_succ']
    exact mul_dvd_mul_left P (ih next)

theorem drain_limit {k n : Nat} {x y : Int} (hx : ¬P ∣ x) (hy : ¬P ∣ y)
    (live : LocalAt codingPrime ((drain k).act (ray 1 (P^n*x) y))) : k < n := by
  by_contra! le
  have div := (pow_dvd_pow P (Nat.succ_le_succ le)).trans (drain_dvd hy live)
  obtain ⟨z,eq⟩ := div
  rw [pow_succ,mul_assoc] at eq
  exact hx ⟨z,mul_left_cancel₀ (pow_ne_zero _ (by decide : P≠0)) eq⟩

end Pipe

theorem power_unit (n : Nat) (h : 0 < n) : ¬P ∣ 1-P^n :=
  one_sub_power_not_dvd _ _ codingPrime_isPrime.1 h

end Planar.Sieve
