import Planar.Flow
import Mathlib.Data.ZMod.Basic

/-!
# Homogeneous coordinates for the shared scans

The wire with offset q and gain s carries A/B as q + s·A/(pB).
At each offset one matrix deletes a blank for every gain. Distinct
gains separate the markers; the blanks need not identify their instruction.
-/

namespace Planar.Sieve
open Mortality Compiler Tape

theorem mod_zero (x : Int) : P ∣ x ↔ (x : ZMod codingPrime) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).symm

theorem factor {n m : Nat} (h : n ≤ m) : P^m = P^n*P^(m-n) := by
  rw [← pow_add, Nat.add_sub_of_le h]

/-- Charted pair, without dividing the integer numerator by the coding prime. -/
def wire (q s A B : Int) := integerVector (s*A+P*q*B) (P*B)

/-- The unshifted channel of gain s. -/
abbrev ray (s A B : Int) := wire 0 s A B

theorem wire_nonzero (q s A : Int) {B : Int} (unit : ¬P ∣ B) : (wire q s A B).Nonzero := by
  right
  have nz : B ≠ 0 := fun h => unit (h ▸ dvd_zero P)
  change ((P*B : Int) : Rat) ≠ 0
  exact_mod_cast mul_ne_zero (by decide : P ≠ 0) nz

theorem wire_sees {A B d : Int} (q s : Int) {x : Int}
    (unit : ¬P ∣ B) (force : A = P*x) (digit : P ∣ x-d*B) :
    Sees (wire q s A B) (q+s*d) := by
  refine ⟨s*x+q*B, B, unit, ?_, scaled (s := P) (by decide) ?_ rfl⟩
  · rw [show s*x+q*B-(q+s*d)*B=s*(x-d*B) by ring]
    exact dvd_mul_of_dvd_right digit s
  · rw [force]
    ring

theorem wire_zero {B x : Int} (q s : Int) (unit : ¬P ∣ B) (more : P ∣ x) :
    Sees (wire q s (P*x) B) q := by
  simpa only [mul_zero, add_zero] using
    wire_sees (d := 0) q s unit (A := P*x) rfl (by simpa using more)

theorem cut_wire {q s A B d U : Int} (eq : A = P*(d*B+U)) :
    SameLine ((Pipe.cut (q+s*d)).act (wire q s A B)) (ray s U B) := by
  rw [wire, Pipe.cut_act]
  refine scaled (s := P) (by decide) ?_ rfl
  rw [eq]
  ring

theorem cut_zero (q s A B : Int) :
    SameLine ((Pipe.cut q).act (wire q s (P*A) B)) (ray s A B) := by
  simpa only [mul_zero, add_zero, zero_mul, zero_add] using
    cut_wire (A := P*A) (B := B) (d := 0) (U := A) (q := q) (s := s) (by simp)

namespace Pipe

private theorem unit_shift {s : Int} (hs : ¬P ∣ s) (h q : Int) : ¬P ∣ s + P*h*q := by
  intro bad
  exact hs ((dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_right P h) q)).mp bad)

/-- Absorb an input gain c, add h times the numerator to the denominator,
and install offset q and gain s for the next instruction. -/
def port (c q s h : Int) (hc : ¬P ∣ c) (hs : ¬P ∣ s) : Pipe :=
  change (s+P*h*q) (q*c) h c (unit_shift hs h q) hc

theorem port_act {c q s h : Int} (hc : ¬P ∣ c) (hs : ¬P ∣ s) (A B : Int) :
    SameLine ((port c q s h hc hs).act (ray c A B)) (wire q s A (B+h*A)) := by
  have nz : c ≠ 0 := fun e => hc (e ▸ dvd_zero P)
  rw [port, ray, wire, change_act]
  exact scaled nz (by ring) (by ring)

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
    exact follow (cut_zero _ _ _ _) ih

theorem drain_dvd {k : Nat} {x y : Int} (hy : ¬P ∣ y)
    (live : LocalAt codingPrime ((drain k).act (ray 1 x y))) : P^(k+1) ∣ x := by
  have visible {v : Int} (localRay : LocalAt codingPrime (ray 1 v y)) : P ∣ v := by
    have imp : LocalAt codingPrime ((cut 0).act (integerVector v y)) := by
      simpa [cut_act,ray,wire] using localRay
    have hit := (deletion_local_iff_dvd codingPrime_isPrime 0 (local_integerVector
      (numerator := v) hy).1 hy (.refl _)).mp imp
    simpa using hit
  induction k generalizing x with
  | zero =>
    rw [drain_zero] at live
    simpa only [Nat.zero_add,pow_one] using visible live
  | succ k ih =>
    have nz := wire_nonzero 0 1 x hy
    obtain ⟨z,rfl⟩ := visible ((drain (k+1)).back nz live)
    rw [drain,chain_act] at live
    have eq := (drain k).congruent (cut_zero 0 1 z y)
    have next := LocalAt.of_sameLine live ((drain k).nz (wire_nonzero 0 1 z hy)) eq.symm
    rw [pow_succ']
    exact mul_dvd_mul_left P (ih next)

theorem drain_limit {k n : Nat} {x y : Int} (hx : ¬P ∣ x) (hy : ¬P ∣ y)
    (live : LocalAt codingPrime ((drain k).act (ray 1 (P^n*x) y))) : k < n := by
  by_contra! le
  have div := (pow_dvd_pow P (Nat.succ_le_succ le)).trans (drain_dvd hy live)
  obtain ⟨z,eq⟩ := div
  rw [pow_succ,mul_assoc] at eq
  exact hx ⟨z,mul_left_cancel₀ (pow_ne_zero _ (by decide : P≠0)) eq⟩

theorem drain_bound {k n : Nat} (live : LocalAt codingPrime ((drain k).act (ray 1 (P^n) 1))) :
    k < n := drain_limit (k := k) (n := n) (x := 1) (y := 1) (by decide) (by decide) (by simpa using live)

end Pipe

theorem power_unit (n : Nat) (h : 0 < n) : ¬P ∣ 1-P^n :=
  one_sub_power_not_dvd _ _ codingPrime_isPrime.1 h

theorem power_hit {n : Nat} (h : 0 < n) : P ∣ P^n := dvd_pow_self _ h.ne'

end Planar.Sieve
