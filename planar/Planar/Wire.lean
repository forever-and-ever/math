import Planar.Flow

/-!
# Homogeneous coordinates for the shared zero scan

The wire with offset q and gain s carries A/B as q + s·A/(pB).
At offset zero every gain uses the same zero-deletion matrix. Distinct
gains separate the markers; the zeros need not identify their instruction.
-/

namespace Planar.Sieve
open Mortality Compiler Tape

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

/-- Read a marker with raw coefficient d. Divide the residual by k
before applying the denominator update. -/
theorem marker {src s dst t k h d A B U : Int}
    (ok : ¬P ∣ s*k) (ot : ¬P ∣ t) (eq : A = P*(d*B+k*U)) :
    SameLine (((cut (src+s*d)).chain (port (s*k) dst t h ok ot)).act (wire src s A B))
      (wire dst t U (B+h*U)) := by
  have eqv : ray s (k*U) B = ray (s*k) U B := by simp only [ray, wire, mul_assoc]
  exact follow ((cut_wire eq).trans (eqv.symm ▸ SameLine.refl _)) (port_act ok ot U B)

theorem zero {src s dst t h A B : Int} (ok : ¬P ∣ s) (ot : ¬P ∣ t) :
    SameLine (((cut src).chain (port s dst t h ok ot)).act (wire src s (P*A) B))
      (wire dst t A (B+h*A)) :=
  follow (cut_zero src s A B) (port_act ok ot A B)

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

theorem drain_bound {k n : Nat} (live : LocalAt codingPrime ((drain k).act (ray 1 (P^n) 1))) :
    k < n := by
  by_contra! le
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
  have join (v : Vec2) : (drain (n+j)).act v = (drain j).act ((drain n).act v) := by
    clear live le
    induction n generalizing v with
    | zero => simp [drain_zero]
    | succ n ih =>
      rw [Nat.succ_add, drain, chain_act, ih,
        show drain (n+1) = (cut 0).chain (drain n) from rfl, chain_act]
  rw [join] at live
  have nz := (drain n).nz (wire_nonzero 0 1 (P^n) (B := 1) (by decide))
  have eq : SameLine ((drain n).act (ray 1 (P^n) 1)) (ray 1 1 1) := by
    simpa only [mul_one] using drain_act n 1 1
  have bad := LocalAt.of_sameLine ((drain j).back nz live)
    (wire_nonzero 0 1 1 (B := 1) (by decide)) eq.symm
  have imp : LocalAt codingPrime ((cut 0).act (integerVector 1 1)) := by
    simpa [cut_act, ray, wire] using bad
  exact (by decide : ¬P ∣ (1 : Int) - 0*1)
    ((deletion_local_iff_dvd codingPrime_isPrime 0 (local_integerVector
      (numerator := 1) (denominator := 1) (by decide : ¬P ∣ 1)).1
      (by decide : ¬P ∣ 1) (.refl _)).mp imp)

end Pipe

theorem power_unit (n : Nat) (h : 0 < n) : ¬P ∣ 1-P^n :=
  one_sub_power_not_dvd _ _ codingPrime_isPrime.1 h

theorem power_hit {n : Nat} (h : 0 < n) : P ∣ P^n := dvd_pow_self _ h.ne'

end Planar.Sieve
