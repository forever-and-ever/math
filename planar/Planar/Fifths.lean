import Planar.Turn

/-! Two leading monomials which have to meet. -/

namespace Planar.Sieve.Test
open Mortality Compiler Tape Flow
variable (t : Test) {f j : Nat} {s A B : Int}

/-- Distinct orders are impossible in the guessing chart if neither
individual coefficient can be read or used to launch a fresh guess. -/
theorem meet (pf : 0 < f) (pj : 0 < j) (unit : ¬P ∣ B)
    (u v r w : Int)
    (pu : Plain (Q+s*u)) (pv : Plain (Q+s*v))
    (bu : Blocked (s*u) r) (bv : Blocked (s*v) w)
    (left : Only (Q+s*u) []) (right : Only (Q+s*v) [])
    (L R : Int) (eq : A = P^f*L+P^j*R) (lo : P ∣ L-u*B) (hi : P ∣ R-v*B)
    {result : Flow} (tie : f=j → t.run (wire Q s A B) ⤳ result) :
    t.run (wire Q s A B) ⤳ check (f=j) result := by
  rcases lt_trichotomy f j with lt | h | gt
  · rw [failed lt.ne]
    refine t.drop pf unit u r pu bu left (D := L+P^(j-f)*R) ?_ ?_
    · rw [eq, factor lt.le]
      ring
    · rw [show L+P^(j-f)*R-u*B=L-u*B+P^(j-f)*R by ring]
      exact dvd_add lo (dvd_mul_of_dvd_left (power_hit (by omega)) _)
  · rw [passed h]
    exact tie h
  · rw [failed gt.ne']
    refine t.drop pj unit v w pv bv right (D := R+P^(f-j)*L) ?_ ?_
    · rw [eq, factor gt.le]
      ring
    · rw [show R+P^(f-j)*L-v*B=R-v*B+P^(f-j)*L by ring]
      exact dvd_add hi (dvd_mul_of_dvd_left (power_hit (by omega)) _)

/-- The three-fifths branch and the row translation share their final marker. -/
theorem tripleEnd {n m : Nat} (pn : 0 < n) (pm : 0 < m) :
    t.run (ray H (-9*P^n) (1-27*P^m)) ⤳ t.paid .three m := by
  have unit : ¬P ∣ 1-27*P^m := by simp (disch := omega) [mod_zero, zero_pow, one_live]
  have lead := t.one (s := H) (A := -9*P^n) pn unit (-9) .triple
    (by decide) (U := -243*P^m)
    (dvd_mul_of_dvd_right (power_hit pm) _) (by ring)
  exact lead.thenDo (t.finish H (-243) 27 (by decide) .three rfl (by ring))

/-- A power normalized so that multiplication encodes the sum of waits. -/
def x (f : Nat) := 3*P^f

/-- Period left after the first collision. -/
def y (f j : Nat) := x f * x f * x j

/-- Numerator before the last projection. -/
def pivot (f j : Nat) := x f+x f*x f-x f*x j-y f j-x f*y f j

/-- Denominator before the last projection. -/
def baseThree (f j : Nat) := 1-x f-x f*x f+y f j+x f*y f j

private theorem confirmThree (pf : 0 < f) :
    t.run (wire Q (-C) (x f-2*y f f-x f*y f f) (1-x f*x f-y f f)) ⤳
      t.paid .three (f+f+f) := by
  have unit : ¬P ∣ 1-x f*x f-y f f := by simp (disch := omega) [x, y, mod_zero, zero_pow, one_live]
  have lead := t.pick (s := -C) (A := x f-2*y f f-x f*y f f) pf unit 3 (-1) .confirm
    (by decide) (by decide) (by decide) (U := 3*(-9*P^(f+f)))
    (by simp (disch := omega) [mod_zero, zero_pow]) (by unfold y x; rw [pow_add]; ring)
  have send := t.port (-C) 3 0 H (-1) (by decide) (by decide) (f := Key.confirm.rest t.board)
    rfl
    (B := 1-x f*x f-y f f) (U := -9*P^(f+f)) (V := 1-27*P^(f+f+f))
    (by unfold y x; simp only [pow_add]; ring)
  exact lead.thenDo (send.thenDo (t.tripleEnd (by omega) (by omega)))

private theorem tripleTest (pf : 0 < f) (pj : 0 < j) :
    t.run (wire Q (-C) (2*x f+x f*x f-x j-x f*x j-2*y f j-x f*y f j)
      (1+x f-x j-x f*x j-y f j)) ⤳ check (f=j) (t.paid .three (f+j+f)) := by
  have unit : ¬P ∣ 1+x f-x j-x f*x j-y f j := by
    simp (disch := omega) [mod_zero, x, y, zero_pow, one_live]
  refine t.meet pf pj unit 6 (-3) (-2) 1 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (6+3*x f-3*x j-6*x f*x j-3*y f j) (-3) (by unfold y x; ring) ?_ ?_ ?_
  · simp (disch := omega) [mod_zero, x, y, zero_pow]
  · simp (disch := omega) [mod_zero, x, y, zero_pow]
  · rintro rfl
    rw [show 2*x f+x f*x f-x f-x f*x f-2*y f f-x f*y f f=x f-2*y f f-x f*y f f by ring,
      show 1+x f-x f-x f*x f-y f f=1-x f*x f-y f f by ring]
    exact t.confirmThree pf

theorem projectThree (pf : 0 < f) (pj : 0 < j) :
    t.run (ray (2*ink) (pivot f j) (baseThree f j)) ⤳ check (f=j) (t.paid .three (f+j+f)) := by
  have unit : ¬P ∣ baseThree f j := by
    simp (disch := omega) [baseThree, mod_zero, x, y, zero_pow, one_live]
  have lead := t.one (s := 2*ink) (A := pivot f j) pf unit 3 .arm (by decide)
    (U := 3*(2*x f+x f*x f-x j-x f*x j-2*y f j-x f*y f j))
    (by simp (disch := omega) [mod_zero, x, y, zero_pow])
    (by unfold pivot baseThree y x; ring)
  refine lead.thenDo (Routes.thenDo ?_ (t.tripleTest pf pj))
  exact t.port (2*ink) 3 Q (-C) 1 (by decide) (by decide) rfl (by unfold baseThree; ring)

end Planar.Sieve.Test
