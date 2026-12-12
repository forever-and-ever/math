import Planar.Echo

/-!
# Starting the two signals

The gate occurs once before any comparison. Reading that one normally
can delay a gate by a pulse, but the delayed reading cannot finish.
-/

namespace Planar.Sieve.Test
open Mortality Compiler Tape Flow
variable (t : Test) {a b j : Nat}

private theorem delayed (rj : j%13=12) (rb : b%13=3) :
    t.start .guess 0 ink (P^j*(-1-2*P^b-(P^b)^2)) (1-P^j-P^j*P^b) ⤳ dead := by
  let D := -1-2*P^b-(P^b)^2
  let V := 1-P^j-P^j*P^b
  let R := -P^b*(2+P^b)-P^j*(1+P^b)
  have v : Fresh V := by simp (disch := omega) [V,Fresh,mod_zero,zero_pow]
  have lead : P ∣ D- -1 := by simp (disch := omega) [D,mod_zero,zero_pow]
  have step := t.pass (q := .guess) (i := 0) (j := 11) (b := false)
    (A := P^j*D) (E := R) (by omega : 0<j) v rfl
    (advance_phase (by change (0+_)%13=11; omega)) lead (by decide)
    (by unfold D V R; ring)
  refine step.thenDo ?_
  rcases lt_or_gt_of_ne (show b≠j by omega) with lt|lt
  · let U := -(2+P^b)-P^(j-b)*(1+P^b)
    exact t.block (j := 1) (D := U) (d := -2) (by omega : 0<b) v
      (by unfold U R; rw [factor lt.le]; ring)
      (advance_phase (by change (12+_)%13=1; omega))
      (by simp (disch := omega) [U,mod_zero,zero_pow]) (by decide)
  · let U := -P^(b-j)*(2+P^b)-(1+P^b)
    exact t.block (j := 10) (D := U) (d := -1) (by omega : 0<j) v
      (by unfold U R; rw [factor lt.le]; ring)
      (advance_phase (by change (12+_)%13=10; omega))
      (by simp (disch := omega) [U,mod_zero,zero_pow]) (by decide)

private theorem initial_one (ra : a%13=2) (rb : b%13=3) :
    t.start .fork 2 ink (echo 0 a b) (1+P^a*(1+P^b)) ⤳ dead := by
  let B := 1+P^a*(1+P^b)
  have b0 : Fresh B := by simp (disch := omega) [B,Fresh,mod_zero,zero_pow]
  rw [echo,show tone 0=1 by decide,one_mul]
  rcases lt_or_gt_of_ne (show a≠b by omega) with lt|lt
  · let D := -(1+P^b)+P^(b-a)
    exact t.negative (D := D) (d := -1) (by decide) (by omega : 0<a) b0
      (by unfold D; rw [factor lt.le]; ring)
      (by simp (disch := omega) [D,mod_zero,zero_pow]) (.inl rfl)
  let j := a-b
  let D := -1-2*P^b-(P^b)^2
  let E := P^j*D
  have rj : j%13=12 := by unfold j; omega
  have low : P ∣ E := dvd_mul_of_dvd_left (power_hit (by omega)) _
  have eq : -P^a*(1+P^b)+P^b=P^b*(B+E) := by
    unfold B E D j; rw [factor lt.le]; ring
  have den : B+E=1-P^j-P^j*P^b := by unfold B E D j; rw [factor lt.le]; ring
  refine (t.arm (q := .fork) (r := .guess) (i := 2) (j := 4) (by decide) rfl
    (by omega : 0<b) b0 eq low (advance_phase (by change (2+_)%13=4; omega))
    (by decide) den (t.delayed rj rb) False.elim).thenDo (Flow.left ?_ (Flow.refl _))
  exact t.negative (d := -1) (D := D) (by decide) (by omega : 0<j) b0 rfl
    (by simp (disch := omega) [D,mod_zero,zero_pow]) (.inl rfl)

theorem launch (safe : t.Secure) (ra : a%13=2) (rb : b%13=3) :
    t.start .fork 0 ink (P^a*(1+P^b)) (1+P^a*(1+P^b)) ⤳ t.offer a b := by
  let B := 1+P^a*(1+P^b)
  have pa : 0<a := by omega
  have fresh : Fresh B := by simp (disch := omega) [B,Fresh,mod_zero,zero_pow]
  have low : P ∣ echo 0 a b := by simp (disch := omega) [echo,mod_zero,zero_pow]
  have den : B+echo 0 a b=1+P^b := by unfold B echo; rw [show tone 0=1 by decide]; ring
  have eq : P^a*(1+P^b)=P^a*(B+echo 0 a b) := by rw [den]
  exact (t.arm (q := .fork) (r := .guess) (i := 0) (j := 1) (by decide) rfl pa fresh eq low
    (advance_phase (by change (0+_)%13=1; omega)) (by decide) den
    (t.evaluate safe pa ra rb) (fun h => (offer_big h).1)).thenDo
    (Flow.right (t.initial_one ra rb) (Flow.refl _))

end Planar.Sieve.Test
