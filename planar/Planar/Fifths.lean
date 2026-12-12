import Planar.Decoy

/-!
# The two readings of the fork

Read its first one with the gate to obtain two fifths. Read an ordinary
one and use the same gate at the next pulse to obtain three fifths.
Both continuations force equality of the two guessed distances.
-/

namespace Planar.Sieve.Test
open Mortality Compiler Tape Flow
variable (t : Test) {f j : Nat}

/-- Denominator just after the second opportunity to use the gate. -/
def joint (x w : Int) := 1+x-w-x*w-x^2*w

private theorem exact_three (rf : f%13=1) :
    t.start .confirm 0 ink (extra (P^f) (P^f)) (joint (P^f) (P^f)) ⤳
      t.paid .three (3*f) := by
  let x := P^f
  let B := joint x x
  let E := -x^2
  have pf : 0<f := by omega
  have b : Fresh B := by simp (disch := omega) [Fresh,B,joint,x,mod_zero,zero_pow]
  have e : P ∣ E := by simp (disch := omega) [E,x,mod_zero,zero_pow]
  have right : t.start .fork 0 H (-E) (B-E) ⤳ t.paid .three (3*f) := by
    rw [show -E=P^(2*f) by unfold E x; rw [pow_mul',neg_neg],
      show B-E=1-P^(3*f) by unfold B E joint x; rw [pow_mul']; ring]
    exact t.triple (by omega) (by omega) (fun h => by have := big h; omega)
  have eq : extra x x=P^f*(B+E) := by unfold extra B E joint x; ring
  refine (t.reflect (i := 0) pf b eq e (advance_phase (by change (0+_)%13=0; omega))
    right (fun h => by have := big h; omega)).thenDo (Flow.right ?_ (Flow.refl _))
  exact t.block (j := 2) (D := -1) (d := -1) (by omega : 0<2*f) b
    (by unfold E x; rw [pow_mul']; ring) (advance_phase (by change (1+_)%13=2; omega))
    (by simp) (by decide)

private theorem second_gate (safe : t.Secure) (rf : f%13=1) (rj : j%13=1) :
    t.start .fork 2 ink (pivotTail (P^f) (P^j)) (pivotBase (P^f) (P^j)) ⤳
      check (f=j) (t.paid .three (3*f)) := by
  let x := P^f
  let w := P^j
  let B := pivotBase x w
  let E := extra x w
  let V := joint x w
  have pf : 0<f := by omega
  have pj : 0<j := by omega
  have b : Fresh B := by simp (disch := omega) [Fresh,B,pivotBase,x,w,mod_zero,zero_pow]
  have v : Fresh V := by simp (disch := omega) [Fresh,V,joint,x,w,mod_zero,zero_pow]
  have e : P ∣ E := by simp (disch := omega) [E,extra,x,w,mod_zero,zero_pow]
  have eq : pivotTail x w=P^f*(B+E) := by unfold B E pivotBase pivotTail extra x; ring
  have den : B+E=V := by unfold B E V joint pivotBase extra; ring
  have choose {out : Flow} := t.arm (out := out) (q := .fork) (r := .confirm) (i := 2) (j := 2) (by decide)
    rfl pf b eq e (advance_phase (by change (2+_)%13=2; omega)) (by decide) den
  rcases lt_trichotomy f j with lt|rfl|lt
  · rw [failed lt.ne]
    let D := 2+x-P^(j-f)-w-2*x*w-x^2*w
    have step : E=P^f*D := by unfold E D extra x w; rw [factor lt.le]; ring
    have two : P ∣ D-2 := by simp (disch := omega) [D,x,w,mod_zero,zero_pow]
    have no := t.block (q := .confirm) (i := 0) (j := 0) pf v step
      (advance_phase (by change (0+_)%13=0; omega)) two (by decide)
    refine (choose no False.elim).thenDo
      (Flow.left (t.false_two (q := .fork) (i := 3) (by decide) pf b step two ?_) (Flow.refl _))
    refine Thin.sum (k := f) (l := j-f) (y := 3+2*x-2*w-3*x*w-2*x^2*w) (z := -1-x)
      (by omega) (by omega) (by omega) ?_ ?_ ?_
    · unfold D B pivotBase x w; rw [factor lt.le]; ring
    · exact not_dvd_digit (d := 3)
        (by simp (disch := omega) [x,w,mod_zero,zero_pow]) (by decide)
    · exact not_dvd_digit (d := -1) (by simp (disch := omega) [x,mod_zero,zero_pow]) (by decide)
  · rw [passed rfl]
    exact (choose (t.exact_three rf) (fun h => by have := big h; omega)).thenDo
      (Flow.right (t.delay safe rf) (Flow.refl _))
  · rw [failed lt.ne']
    let D := P^(f-j)*(2+x)-1-x-2*x^2-x^3
    have step : E=P^j*D := by unfold E D x w extra; rw [factor lt.le]; ring
    have neg : P ∣ D- -1 := by simp (disch := omega) [D,x,mod_zero,zero_pow]
    have no := t.block (q := .confirm) (i := 0) (j := 0) pj v step
      (advance_phase (by change (0+_)%13=0; omega)) neg (by decide)
    exact (choose no False.elim).thenDo (Flow.left
      (t.negative (q := .fork) (i := 3) (by decide) pj b step neg (.inl rfl)) (Flow.refl _))

/-- The two possible charges after both guesses. -/
def fifths (t : Test) (f : Nat) :=
  fork (t.paid .two (2*f)) (t.paid .three (3*f))

theorem fifths_big {t : Test} (win : (t.fifths f).succeeds) : 14≤f := by
  rcases win with win|win <;> have := big win <;> omega

theorem pivot (safe : t.Secure) (rf : f%13=1) (rj : j%13=1) :
    t.start .fork 0 ink ((P^f)^2-(P^f)^3*P^j) (pivotBase (P^f) (P^j)) ⤳
      check (f=j) (t.fifths f) := by
  let x := P^f
  let w := P^j
  let B := pivotBase x w
  let E := pivotTail x w
  have b : Fresh B := by simp (disch := omega) [Fresh,B,pivotBase,x,w,mod_zero,zero_pow]
  have e : P ∣ E := by simp (disch := omega) [E,pivotTail,x,w,mod_zero,zero_pow]
  have eq : x^2-x^3*w=P^(2*f)*(B+E) := by unfold B E pivotBase pivotTail x; rw [pow_mul']; ring
  have den : B+E=1-x*w := by unfold B E pivotBase pivotTail; ring
  have path := t.arm (q := .fork) (r := .confirm) (i := 0) (j := 1) (by decide) rfl
    (by omega : 0<2*f) b eq e (advance_phase (by change (0+_)%13=1; omega))
    (by decide) den (t.pair safe rf rj) (fun h => by have := big h.2; omega)
  refine path.thenDo ((Flow.both (t.second_gate safe rf rj) (Flow.refl _)).thenDo ?_)
  exact ⟨fun _ h => Or.elim h (fun v => ⟨v.1,.inr v.2⟩) (fun v => ⟨v.1,.inl v.2⟩),
    fun ⟨h,w⟩ => Or.elim w (fun v => .inr ⟨h,v⟩) (fun v => .inl ⟨h,v⟩)⟩

end Planar.Sieve.Test
