import Planar.Division

/-!
# Two fifths and three fifths

The fifths use two guesses. Let a and b be the periods left by the first,
and f the distance to the first marker after the second. A collision forces
b=a+f. Write a=f+j. Each exit below checks f=j, hence a+b=5f, while
retaining either 2f or 3f as a power. No division of a counter is a primitive.
-/

namespace Planar.Sieve.Test
open Mortality Compiler Tape Flow
variable (t : Test) {s A B : Int} {f j : Nat}

/-- Two terms of distinct possible orders. Neither coefficient alone has
an exit, so any successful word must encounter their collision. -/
theorem collide (pf : 0 < f) (pj : 0 < j) (unit : ¬P ∣ B)
    (u v : Int) (left : Only (s*u) []) (right : Only (s*v) [])
    (L R : Int) (eq : A = P^f*L+P^j*R) (lo : P ∣ L-u*B) (hi : P ∣ R-v*B)
    {result : Flow} (tie : f=j → t.run (ray s A B) ⤳ result) :
    t.run (ray s A B) ⤳ check (f=j) result := by
  rcases lt_trichotomy f j with lt | h | gt
  · rw [failed lt.ne]
    refine t.miss pf unit u left (D := L+P^(j-f)*R) ?_ ?_
    · rw [eq, factor lt.le]
      ring
    · rw [show L+P^(j-f)*R-u*B=L-u*B+P^(j-f)*R by ring]
      exact dvd_add lo (dvd_mul_of_dvd_left (power_hit (by omega)) _)
  · rw [passed h]
    exact tie h
  · rw [failed gt.ne']
    refine t.miss pj unit v right (D := R+P^(f-j)*L) ?_ ?_
    · rw [eq, factor gt.le]
      ring
    · rw [show R+P^(f-j)*L-v*B=R-v*B+P^(f-j)*L by ring]
      exact dvd_add hi (dvd_mul_of_dvd_left (power_hit (by omega)) _)

private theorem lastTwo (pf : 0 < f) :
    t.run (ray 139 (-8*P^(f+f+f)) (1-4*P^(f+f))) ⤳ t.paid .two (f+f) := by
  have unit : ¬P ∣ 1-4*P^(f+f) := by simp (disch := omega) [mod_zero, zero_pow, one_live]
  have lead := t.one (s := 139) (A := -8*P^(f+f+f)) (by omega : 0 < f+f+f)
    unit (-8) .two (by decide) (U := -32*P^(f+f))
    (dvd_mul_of_dvd_right (power_hit (by omega)) _) (by ring)
  exact lead.thenDo (t.finish 139 (-32) 4 (by decide) .two rfl (by ring))

private theorem lastThree (pf : 0 < f) :
    t.run (ray 151 (-4*P^(f+f)) (1-8*P^(f+f+f))) ⤳ t.paid .three (f+f+f) := by
  have unit : ¬P ∣ 1-8*P^(f+f+f) := by simp (disch := omega) [mod_zero, zero_pow, one_live]
  have lead := t.one (s := 151) (A := -4*P^(f+f)) (by omega : 0 < f+f)
    unit (-4) .three (by decide) (U := -32*P^(f+f+f))
    (dvd_mul_of_dvd_right (power_hit (by omega)) _) (by ring)
  exact lead.thenDo (t.finish 151 (-32) 8 (by decide) .three rfl (by ring))

section
/-- A power normalized so that products encode sums of the guessed lengths. -/
def x (f : Nat) := 2*P^f

/-- The longer period after the first collision, written as a product. -/
def y (f j : Nat) := x f * x f * x j

private theorem pairTest (pf : 0 < f) (pj : 0 < j) :
    t.run (ray 139 (x f-x j-y f j) (1-x f*x j)) ⤳
      check (f=j) (t.paid .two (f+j)) := by
  have unit : ¬P ∣ 1-x f*x j := by simp (disch := omega) [x, mod_zero, zero_pow, one_live]
  refine t.collide pf pj unit 2 (-2) (by decide) (by decide)
    (2-2*x f*x j) (-2) (by unfold y x; ring) ?_ ?_ ?_
  · simp (disch := omega) [mod_zero, x, zero_pow]
  · simp (disch := omega) [mod_zero, x, zero_pow]
  · rintro rfl
    rw [show x f-x f-y f f = -8*P^(f+f+f) by unfold y x; simp only [pow_add]; ring,
      show x f*x f = 4*P^(f+f) by unfold x; rw [pow_add]; ring]
    exact t.lastTwo pf

private theorem confirmThree (pf : 0 < f) :
    t.run (ray 149 (x f-2*y f f-x f*y f f) (1-x f*x f-y f f)) ⤳
      t.paid .three (f+f+f) := by
  have unit : ¬P ∣ 1-x f*x f-y f f := by simp (disch := omega) [x, y, mod_zero, zero_pow, one_live]
  have lead := t.one (s := 149) (A := x f-2*y f f-x f*y f f) pf unit 2 .confirm
    (by decide) (U := 2*(-4*P^(f+f))) (by simp (disch := omega) [mod_zero, zero_pow])
    (by unfold y x; rw [pow_add]; ring)
  have send := t.port 149 2 0 151 (-1) (by decide) (by decide) (f := Key.confirm.rest t.board)
    rfl (B := 1-x f*x f-y f f) (U := -4*P^(f+f)) (V := 1-8*P^(f+f+f))
    (by unfold y x; simp only [pow_add]; ring)
  exact lead.thenDo (send.thenDo (t.lastThree pf))

private theorem tripleTest (pf : 0 < f) (pj : 0 < j) :
    t.run (ray 149 (2*x f+x f*x f-x j-x f*x j-2*y f j-x f*y f j)
      (1+x f-x j-x f*x j-y f j)) ⤳ check (f=j) (t.paid .three (f+j+f)) := by
  have unit : ¬P ∣ 1+x f-x j-x f*x j-y f j := by
    simp (disch := omega) [mod_zero, x, y, zero_pow, one_live]
  refine t.collide pf pj unit 4 (-2) (by decide) (by decide)
    (4+2*x f-2*x j-4*x f*x j-2*y f j) (-2) (by unfold y x; ring) ?_ ?_ ?_
  · simp (disch := omega) [mod_zero, x, y, zero_pow]
  · simp (disch := omega) [mod_zero, x, y, zero_pow]
  · rintro rfl
    rw [show 2*x f+x f*x f-x f-x f*x f-2*y f f-x f*y f f=x f-2*y f f-x f*y f f by ring,
      show 1+x f-x f-x f*x f-y f f=1-x f*x f-y f f by ring]
    exact t.confirmThree pf

/-- Numerator shared by the two projections before their different denominator updates. -/
def pivot (f j : Nat) := x f+x f*x f-x f*x j-y f j-x f*y f j

/-- Denominator on the three-fifths exit. -/
def baseThree (f j : Nat) := 1-x f-x f*x f+y f j+x f*y f j

theorem projectTwo (pf : 0 < f) (pj : 0 < j) :
    t.run (ray 131 (pivot f j) (1-x f*x j)) ⤳
      check (f=j) (t.paid .two (f+j)) := by
  have unit : ¬P ∣ 1-x f*x j := by simp (disch := omega) [mod_zero, x, zero_pow, one_live]
  have lead := t.one (s := 131) (A := pivot f j) pf unit 2 .pair (by decide)
    (U := 2*(x f-x j-y f j)) (by simp (disch := omega) [mod_zero, x, y, zero_pow])
    (by unfold pivot y x; ring)
  refine lead.thenDo (Routes.thenDo ?_ (t.pairTest pf pj))
  exact t.port 131 2 0 139 0 (by decide) (by decide) rfl (by ring)

theorem projectThree (pf : 0 < f) (pj : 0 < j) :
    t.run (ray 137 (pivot f j) (baseThree f j)) ⤳
      check (f=j) (t.paid .three (f+j+f)) := by
  have unit : ¬P ∣ baseThree f j := by
    simp (disch := omega) [baseThree, mod_zero, x, y, zero_pow, one_live]
  have lead := t.one (s := 137) (A := pivot f j) pf unit 2 .check (by decide)
    (U := 2*(2*x f+x f*x f-x j-x f*x j-2*y f j-x f*y f j))
    (by simp (disch := omega) [mod_zero, x, y, zero_pow])
    (by unfold pivot baseThree y x; ring)
  refine lead.thenDo (Routes.thenDo ?_ (t.tripleTest pf pj))
  exact t.port 137 2 0 149 1 (by decide) (by decide) rfl (by unfold baseThree; ring)

end
end Planar.Sieve.Test
