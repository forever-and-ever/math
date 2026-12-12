import Planar.Pair

/-!
# Delaying the gate

There is no syntax that forces the shared gate to be used at the
first or second pulse. This file eliminates the third and fourth.
A delayed reflection can reach the three-fifths exit, but only with
a negative leading error.
-/

namespace Planar.Sieve.Test
open Mortality Compiler Tape Flow
variable (t : Test) {f : Nat}

private theorem fourth (rf : f%13=1) :
    t.start .confirm 0 ink (-(P^f)^2-2*(P^f)^3-(P^f)^4)
      (1-P^f-2*(P^f)^2-(P^f)^3) ⤳ dead := by
  let x := P^f
  let B := 1-x-2*x^2-x^3
  let D := -1-2*x-x^2
  let S := -3-3*x-x^2
  have pf : 0<f := by omega
  have fresh : Fresh B := by simp (disch := omega) [Fresh,B,x,mod_zero,zero_pow]
  have low : P ∣ D- -1 := by simp (disch := omega) [D,x,mod_zero,zero_pow]
  have next : P ∣ S- -3 := by simp (disch := omega) [S,x,mod_zero,zero_pow]
  have eq : D+B=P^f*S := by unfold D B S x; ring
  refine t.intercept (D := D) (by decide) (by omega : 0<2*f) fresh
    (by unfold D x; rw [pow_mul']; ring) (advance_phase (by change (0+_)%13=1; omega))
    low eq ?_ (t.no_bids ?_)
  · exact t.block (j := 2) pf fresh rfl (advance_phase (by change (2+_)%13=2; omega)) next (by decide)
  · intro k p _ r
    exact t.negative_bid p r pf fresh eq next (.inr (.inl rfl))

private theorem third (safe : t.Secure) (rf : f%13=1) :
    t.start .confirm 0 ink (P^f-(P^f)^2-2*(P^f)^3-(P^f)^4)
      (1-2*(P^f)^2-(P^f)^3) ⤳ dead := by
  let x := P^f
  let B := 1-2*x^2-x^3
  let E := -x
  have pf : 0<f := by omega
  have b : Fresh B := by simp (disch := omega) [B,x,Fresh,mod_zero,zero_pow]
  have low : P ∣ E := dvd_neg.mpr (power_hit pf)
  have eq : x-x^2-2*x^3-x^4=P^f*(B+E) := by unfold B E x; ring
  have exit : t.start .fork 0 H (-E) (B-E) ⤳ dead := by
    refine t.wrong_exit (D := -1+2*x+x^2) safe pf (b.sub low) ?_ pf (.inl ⟨rfl,.inr rf⟩) ?_
    · unfold E B x; ring
    · simp (disch := omega) [x,mod_zero,zero_pow]
  refine (t.reflect (i := 0) pf b eq low (advance_phase (by change (0+_)%13=0; omega))
    exit False.elim).thenDo (Flow.left ?_ (Flow.refl _))
  let S := -2-x
  have step : -1+B=P^(2*f)*S := by unfold B S x; rw [pow_mul']; ring
  have next : P ∣ S- -2 := by simp (disch := omega) [S,x,mod_zero,zero_pow]
  refine t.intercept (D := -1) (by decide) pf b (by unfold E x; ring)
    (advance_phase (by change (1+_)%13=1; omega)) (by simp) step ?_ (t.no_bids ?_)
  · exact t.block (j := 3) (by omega : 0<2*f) b rfl
      (advance_phase (by change (2+_)%13=3; omega)) next (by decide)
  · intro k p l r
    exact t.negative_bid p r (by omega) b step next (.inr (.inr (by omega)))

/-- Denominator at the choice between the two fifths. -/
def pivotBase (x w : Int) := 1-x-x^2+x^2*w+x^3*w

/-- Numerator after two ordinary readings of a one. -/
def extra (x w : Int) := 2*x+x^2-w-x*w-2*x^2*w-x^3*w

theorem delay (safe : t.Secure) (rf : f%13=1) :
    t.start .fork 3 ink (extra (P^f) (P^f)) (pivotBase (P^f) (P^f)) ⤳ dead := by
  let x := P^f
  let B := pivotBase x x
  let E := x-x^2-2*x^3-x^4
  let R := -x^2-2*x^3-x^4
  have pf : 0<f := by omega
  have b : Fresh B := by simp (disch := omega) [Fresh,B,pivotBase,x,mod_zero,zero_pow]
  have e : P ∣ E := by simp (disch := omega) [E,x,mod_zero,zero_pow]
  have r : P ∣ R := by simp (disch := omega) [R,x,mod_zero,zero_pow]
  have lead : extra x x=P^f*(B+E) := by unfold B E pivotBase extra x; ring
  have first : B+E=1-2*x^2-x^3 := by unfold B E pivotBase; ring
  have step : E=P^f*(B+R) := by unfold B E R pivotBase x; ring
  have last : B+R=1-x-2*x^2-x^3 := by unfold B R pivotBase; ring
  refine (t.arm (i := 3) (j := 3) (q := .fork) (r := .confirm) (by decide) rfl pf b lead e
    (advance_phase (by change (3+_)%13=3; omega)) (by decide) first
    (t.third safe rf) False.elim).thenDo (Flow.left ?_ (Flow.refl _))
  refine (t.arm (i := 4) (j := 4) (q := .fork) (r := .confirm) (by decide) rfl pf b step r
    (advance_phase (by change (4+_)%13=4; omega)) (by decide) last
    (t.fourth rf) False.elim).thenDo (Flow.left ?_ (Flow.refl _))
  exact t.negative (D := -1-2*x-x^2) (by decide) (by omega : 0<2*f) b
    (by unfold R x; rw [pow_mul']; ring) (d := -1)
    (by simp (disch := omega) [x,mod_zero,zero_pow]) (.inl rfl)

end Planar.Sieve.Test
