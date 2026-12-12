import Planar.Block

/-!
# The extra coincidence at the seventh position

If the split is twice as far from the pulse as the competing signal,
a second one appears. On the guessing background this gives two
more ordinary bits at most. On the zero background it gives a two
with the wrong higher digits.
-/

namespace Planar.Sieve
open Mortality Compiler Tape Flow

theorem Fresh.small {B : Int} (h : Fresh B) : (B : ZMod codingPrime)=1 := by
  simpa [Fresh,mod_zero,sub_eq_zero] using h

theorem not_dvd_digit {D d : Int} (low : P ∣ D-d) (nonzero : ¬P ∣ d) : ¬P ∣ D :=
  fun h => nonzero ((dvd_sub_right h).mp low)

namespace Test
variable (t : Test) {C W : Int} {e : Nat}

/-- A coincident pulse, in units of the leading power. -/
def double (z c w : Int) := (1+z^2)*c+z^2*(1+z+z^2)*w

/-- Denominator after arming at the first of the two ones. -/
def face (z c w : Int) := (1-z+z^2)*c+z^4*w

private theorem double_arm (re : e%13=7) (c : Fresh C) (w : P ∣ W) :
    t.start .confirm 0 ink (P^e*double (P^e) C W) (face (P^e) C W) ⤳ dead := by
  let z := P^e
  let S := double z C W
  let V := face z C W
  let D := C+z*(1+z)*W
  let E := (1-z)*C+(1+z-z^3)*W
  have fresh : Fresh V := by simp (disch := omega) [V,z,face,Fresh,mod_zero,zero_pow,c.small]
  have first : P ∣ S-1 := by simp (disch := omega) [S,double,z,mod_zero,zero_pow,c.small]
  have last : P ∣ E-1 := by
    simp (disch := omega) [E,z,mod_zero,zero_pow,c.small,(mod_zero _).mp w]
  have pos : 0<e := by omega
  have pass := t.pass (q := .confirm) (i := 0) (j := 6) (b := true) (A := P^e*S) (E := P^e*D)
    pos fresh rfl (advance_phase (by change (0+(e-1))%13=6; omega)) first (by decide)
    (by unfold S V D z double face; ring)
  have eq : P^e*D=P^e*(V+P^e*E) := by unfold D E V z face; ring
  have low := dvd_mul_of_dvd_left (power_hit pos) E
  refine pass.thenDo ((t.reflect pos fresh eq low
    (advance_phase (by change (7+(e-1))%13=0; omega)) ?_ (out := dead) False.elim).thenDo
    (Flow.left ?_ (Flow.refl _)))
  · exact t.minus_gain (D := -E) pos (fresh.sub low) (by ring)
      (by rw [show -E- -1= -(E-1) by ring]; exact dvd_neg.mpr last)
  · exact t.block (j := 7) pos fresh rfl
      (advance_phase (by change (1+(e-1))%13=7; omega)) last (by decide)

private theorem double_plain (re : e%13=7) (c : Fresh C) (w : P ∣ W) :
    t.start .trap 7 ink (P^e*double (P^e) C W)
      (face (P^e) C W-P^e*double (P^e) C W) ⤳ dead := by
  let z := P^e
  let S := double z C W
  let F := face z C W-z*S
  let E := 2*C+z^2*C+z*(1+2*z+z^2+z^3)*W
  have pos : 0<e := by omega
  have fresh : Fresh F := by simp (disch := omega) [F,face,z,Fresh,mod_zero,zero_pow,c.small]
  have label : Fresh S := by simp (disch := omega) [S,z,double,Fresh,mod_zero,zero_pow,c.small]
  have eq : P^e*S=P^e*(F+P^e*E) := by unfold F S E z double face; ring
  have two : P ∣ E-2 := by simp (disch := omega) [E,z,mod_zero,zero_pow,c.small]
  have low := dvd_mul_of_dvd_left (power_hit pos) E
  have den : F+P^e*E=S := by unfold F S E z double face; ring
  have go := t.block (q := .confirm) (i := 0) (j := 6) (A := P^e*E) pos label rfl
    (advance_phase (by change (0+(e-1))%13=6; omega)) two (by decide)
  refine (t.arm (r := .confirm) (q := .trap) (i := 7) (j := 0) (by decide) rfl pos fresh eq low
    (advance_phase (by change (7+(e-1))%13=0; omega)) (by decide) den go False.elim).thenDo
    (Flow.left (t.false_two (by decide) pos fresh rfl two ?_) (Flow.refl _))
  let R := 4*C-z*C+2*z^2*C+(1+2*z+3*z^2+z^3+2*z^4)*W
  refine Thin.single (k := e) (y := R) (by omega) ?_ ?_
  · unfold E F R S double face z; ring
  · exact not_dvd_digit (d := 4)
      (by simp (disch := omega) [mod_zero,R,z,c.small,(mod_zero _).mp w,zero_pow]) (by decide)

theorem double_dead (re : e%13=7) (c : Fresh C) (w : P ∣ W) :
    t.start .trap 0 ink (P^e*face (P^e) C W)
      (face (P^e) C W-P^e*double (P^e) C W) ⤳ dead := by
  let V := face (P^e) C W
  let R := P^e*double (P^e) C W
  have low : P ∣ R := dvd_mul_of_dvd_left (power_hit (by omega)) _
  have fresh : Fresh V := by simp (disch := omega) [V,face,Fresh,mod_zero,zero_pow,c.small]
  exact (t.arm (r := .confirm) (q := .trap) (i := 0) (j := 6) (by decide) rfl (by omega : 0<e)
    (A := P^e*V) (fresh.sub low) (by rw [sub_add_cancel]) low (advance_phase (by change (0+(e-1))%13=6; omega))
    (by decide) (sub_add_cancel V R) (t.double_arm re c w) False.elim).thenDo
      (Flow.left (t.double_plain re c w) (Flow.refl _))

end Test
end Planar.Sieve
