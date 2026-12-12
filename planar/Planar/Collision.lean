import Planar.Pair

/-!
# The collision after the second split

A legal guess leaves one of two amplitudes for the later pulse. The
positive amplitude can collide; the negative one cannot take either exit.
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

/-- The two outputs available after a successful second guess. -/
def fifths (a b : Nat) : Flow := fork (t.paid .two a) (t.paid .three b)

private theorem projections (pf : 0 < f) (pj : 7 ≤ j) :
    t.run (ray (6*C) (x f*x f-x f*y f j) (baseThree f j)) ⤳
      check (f=j) (t.fifths (f+j) (f+j+f)) := by
  have unit : ¬P ∣ baseThree f j := by
    simp (disch := omega) [baseThree, mod_zero, x, y, zero_pow, one_live]
  have split := t.choice (s := 6*C) (A := x f*x f-x f*y f j) (by omega : 0 < f+f)
    unit 9 .two .twins (by decide) (U := 9*pivot f j)
    (by simp (disch := omega) [mod_zero, pivot, x, y, zero_pow])
    (by unfold baseThree pivot y x; rw [pow_add]; ring)
  have raw : ray (6*C) (9*pivot f j) (baseThree f j) =
      ray (2*ink) (pivot f j) (baseThree f j) := by unfold ray wire ink; congr 1; ring
  have noop (v : Vec2) : (Key.two.rest t.board).act v = v := Pipe.drain_zero v
  rw [raw, noop] at split
  refine (split.thenDo ((t.projectThree pf (by omega : 0 < j)).fork
    (t.projectTwo pf pj))).thenDo ?_
  exact ⟨fun _ h => h.elim (fun a => ⟨a.1, .inr a.2⟩) (fun a => ⟨a.1, .inl a.2⟩),
    fun h => h.2.elim (fun a => .inr ⟨h.1,a⟩) (fun a => .inl ⟨h.1,a⟩)⟩

/-- Denominator at the second comparison. -/
def period (b : Nat) := 1+27*P^b

theorem period_unit {b : Nat} (hb : 0 < b) : ¬P ∣ period b := by
  simp (disch := omega) [period, mod_zero, zero_pow, one_live]

/-- Numerator after a split that leaves f positions before the marker. -/
def pulse (m : Int) (f e b : Nat) := -x f * period b + x f*(m*P^e)

variable {e b : Nat} {m : Int}

theorem compare (pf : 0 < f) (pe : 0 < e) (pb : 0 < b) :
    let L := m*P^e+pulse m f e b
    t.leave (-C) (-9*period b + 9*m*P^e) (period b) f ⤳
      t.run (ray (6*C) L (period b-m*P^e-L)) := by
  intro L
  have unit : ¬P ∣ period b+pulse m f e b := by
    simp (disch := omega) [pulse, period, x, mod_zero, zero_pow, one_live]
  have send : t.leave (-C) (-9*period b + 9*m*P^e) (period b) f ⤳
      t.run (ray G (-pulse m f e b) (period b+pulse m f e b)) := by
    rw [leave, show P^f*(-9*period b+9*m*P^e)= -3*(-pulse m f e b) by unfold pulse x; ring]
    exact t.port (-C) (-3) 0 G (-1) (by decide) (by decide) rfl (by ring)
  have lead := t.one (s := G) (A := -pulse m f e b) pf unit 3 .test
    (by decide) (U := -3*L)
    (by simp (disch := omega) [mod_zero, L, pulse, period, x, zero_pow])
    (by unfold L pulse x; ring)
  exact send.thenDo (lead.thenDo (t.port G (-3) 0 (6*C) (-2) (by decide) (by decide)
    rfl (by unfold L; ring)))

theorem balance (pf : 0 < f) (pe : 0 < e) (pj : 7 ≤ j) :
    t.leave (-C) (-9*period (f+j+e)+9*3*P^e) (period (f+j+e)) f ⤳
      check (f=e) (check (f=j) (t.fifths (f+j) (f+j+e))) := by
  let b := f+j+e
  have pb : 0 < b := by unfold b; omega
  let L := 3*P^e+pulse 3 f e b
  have unit : ¬P ∣ period b-3*P^e-L := by
    simp (disch := omega) [L, pulse, period, x, mod_zero, zero_pow, one_live]
  have pass : t.leave (-C) (-9*period b+9*3*P^e) (period b) f ⤳
      t.run (ray (6*C) L (period b-3*P^e-L)) := t.compare pf pe pb
  refine pass.thenDo (t.collide pf pe unit (-3) 3 (by decide) (by decide)
    (-3*period b+9*P^e) 3 (by unfold L pulse x; ring) ?_ ?_ ?_)
  · simp (disch := omega) [L, pulse, x, period, mod_zero, zero_pow]
  · simp (disch := omega) [L, pulse, x, period, mod_zero, zero_pow]
  · rintro rfl
    have h : L=x f*x f-x f*y f j := by
      unfold L b pulse period y x
      simp only [pow_add]
      ring
    rw [h, show period b - 3*P^f - (x f*x f-x f*y f j) = baseThree f j by
      unfold baseThree b period y x; simp only [pow_add]; ring]
    exact t.projections pf pj

/-- An attempted split after advancing past the first periodic marker
cannot pay. All three possible leading digits are excluded. -/
theorem overrun (pf : 0 < f) (pe : 0 < e) (pb : 0 < b) :
    t.leave (-C) (-9*period b+9*(-81)*P^e) (period b) f ⤳ dead := by
  let L := -81*P^e+pulse (-81) f e b
  have unit : ¬P ∣ period b- -81*P^e-L := by
    simp (disch := omega) [L, pulse, period, x, mod_zero, zero_pow, one_live]
  have test : t.run (ray (6*C) L (period b- -81*P^e-L)) ⤳ check (f=e) dead := by
    refine t.collide pf pe unit (-3) (-81) (by decide) (by decide)
      (-3*period b-243*P^e) (-81) (by unfold L pulse x; ring) ?_ ?_ ?_
    · simp (disch := omega) [L, pulse, x, period, mod_zero, zero_pow]
    · simp (disch := omega) [L, pulse, x, period, mod_zero, zero_pow]
    · rintro rfl
      refine t.miss pf unit (-84) (by decide) (D := -81-3*period b-243*P^f) ?_ ?_
      · unfold L pulse x; ring
      · simp (disch := omega) [L, pulse, x, period, mod_zero, zero_pow]
        ring
  exact (t.compare pf pe pb).thenDo (test.thenDo ⟨fun _ h => h.2,False.elim⟩)

end Planar.Sieve.Test
