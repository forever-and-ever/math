import Planar.Pulse
import Mathlib.Data.ZMod.Basic

/-!
# Division by two and three

Split N into a+b. Two marker scans turn the unary input into the difference
of a periodic stream of period b and a single marker at a. One collision
tests a=b. Reading one periodic marker first tests a=2b instead.
-/

namespace Planar.Sieve
open Mortality Compiler Tape Flow

theorem one_live : (1 : ZMod codingPrime) ≠ 0 := by decide

theorem mod_zero (x : Int) : P ∣ x ↔ (x : ZMod codingPrime) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).symm

theorem factor {n m : Nat} (h : n ≤ m) : P^m = P^n*P^(m-n) := by
  rw [← pow_add, Nat.add_sub_of_le h]

/-- Numerator of −4pᵃ + 8pᵇ/(1+8pᵇ). -/
def probe (a b : Nat) := -4*P^a*(1+8*P^b)+8*P^b

/-- Denominator of the two-stream comparison. -/
def period (b : Nat) := 1+8*P^b

theorem period_unit {b : Nat} (hb : 0 < b) : ¬P ∣ period b := by
  simp (disch := omega) [period, mod_zero, zero_pow, one_live]

namespace Test
variable (t : Test) {a b : Nat}

/-- Two possible exact quotients after a split. -/
def divisions (a b : Nat) : Flow :=
  fork (check (a=b) (t.paid .half b)) (check (a=b+b) (t.paid .third b))

private theorem third {j : Nat} (hj : 0 < j) (hb : 0 < b) :
    t.run (ray 109 (-4*P^j*period b-64*P^b) (period b)) ⤳
      check (j=b) (t.paid .third b) := by
  rcases lt_trichotomy j b with lt | rfl | gt
  · rw [failed lt.ne]
    refine t.miss hj (period_unit hb) (-4) (by decide)
      (D := -4*period b-64*P^(b-j)) ?_ ?_
    · conv => lhs; rhs; rw [factor lt.le]
      ring
    · simp (disch := omega) [mod_zero, zero_pow]
  · rw [passed rfl]
    refine (t.one hj (period_unit hj) (-68) .finishThird (by decide)
      (U := 512*P^j) (dvd_mul_of_dvd_right (power_hit hj) _) ?_).thenDo ?_
    · unfold period
      ring
    · exact t.finish 109 512 (-8) (by decide) .third rfl (by unfold period; ring)
  · rw [failed gt.ne']
    refine t.miss hb (period_unit hb) (-64) (by decide)
      (D := -4*P^(j-b)*period b-64) ?_ ?_
    · rw [factor gt.le]
      ring
    · simp (disch := omega) [mod_zero, period, zero_pow]

theorem divide (ha : 0 < a) (hb : 0 < b) :
    t.run (ray 107 (probe a b) (period b)) ⤳ t.divisions a b := by
  unfold divisions
  rcases lt_trichotomy a b with lt | rfl | gt
  · have miss := t.miss (s := 107) (A := probe a b) ha (period_unit hb) (-4) (by decide)
      (D := -4*period b+8*P^(b-a)) (by
        unfold probe period
        conv => lhs; rhs; rw [factor lt.le]
        ring) (by simp (disch := omega) [mod_zero, zero_pow])
    exact miss.reject (fun h => h.elim (fun x => lt.ne x.1) (fun x => by have := x.1; omega))
  · have leading := t.one (s := 107) (A := probe a a) ha (period_unit ha) 4 .half (by decide)
      (U := -64*P^a) (dvd_mul_of_dvd_right (power_hit ha) _) (by unfold probe period; ring)
    have done := leading.thenDo (t.finish 107 (-64) (-8) (by decide) .half rfl
      (by unfold period; ring))
    exact ⟨fun n h => .inl ⟨rfl, done.1 n h⟩,
      fun h => h.elim (fun x => done.2 x.2) (fun x => by have := x.1; omega)⟩
  · have pos : 0 < a-b := by omega
    let R := -4*P^(a-b)*period b-64*P^b
    have low : P ∣ 1*R := by simp (disch := omega) [mod_zero, R, zero_pow]
    have leading := t.one (s := 107) (A := probe a b) hb (period_unit hb) 8 .third (by decide)
      low (by unfold probe R period; rw [factor gt.le]; ring)
    have step := leading.thenDo (t.port 107 1 0 109 0 (by decide) (by decide) rfl
      (V := period b) (by ring))
    have done := step.thenDo (t.third pos hb)
    exact ⟨fun n h => .inr ⟨by have := (done.1 n h).1; omega, (done.1 n h).2⟩,
      fun h => h.elim (fun x => False.elim (gt.ne' x.1))
        (fun x => done.2 ⟨by have := x.1; omega, x.2⟩)⟩

end Test
end Planar.Sieve
