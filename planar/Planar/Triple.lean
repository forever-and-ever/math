import Planar.Turn

/-!
# The shared final pulse

The translation and the three-fifths exit have the same last action.
After removing its marker they differ only in the exponent still in
the denominator.
-/

namespace Planar.Sieve
open Mortality Compiler Tape Flow

/-- Numerator of the confirmation request after the arm. -/
def confirm (x w : Int) := -2*x+x^2+w-x*w+2*x^2*w-x^3*w

/-- Denominator at the confirmation request. -/
def joint (x w : Int) := 1-x+w-x*w+x^2*w

namespace Test
variable (t : Test) {f j k n : Nat}

theorem triple (pk : 0<k) (pn : 0<n)
    (long : (t.paid .three n).succeeds → 8≤k) {i : Phase} (phase : ahead i (k-1)=2) :
    t.start .fork i H (P^k) (1+P^n) ⤳ t.paid .three n := by
  have fresh : Fresh (1+P^n) := by simp [Fresh,power_hit pn]
  rw [show P^k=P^k*1 by ring]
  have scan := t.quiet (q := .fork) (by decide) H (by omega : 0<k) fresh.unit
    (D := 1) (A := P^k*1) rfl phase
  have digit : P ∣ H*1-ink*25928*(1+P^n) := by
    rw [show H*1-ink*25928*(1+P^n)=H-ink*25928-ink*25928*P^n by ring]
    exact dvd_sub (by decide) (dvd_mul_of_dvd_right (power_hit pn) _)
  have see := signal_head Chart.fork 2 fresh.unit (d := 25928) digit (by decide) (by decide)
  refine scan.thenDo (fire (a := .triple) see (by decide) (by decide) (by intro; rfl)
    ?_ (t.charge .three n) (fun h => by have := long h; omega))
  have first := cut_pulse (q := .fork) (i := 2) (s := H) (d := H)
    (D := 1) (B := 1+P^n) (t := -H) (U := P^n) (by ring)
  have port := Pipe.port_act (c := -H) (q := 0) (s := 1) (h := -1)
    (by decide) (by decide) (P^n) (1+P^n)
  rw [show 1+P^n+ -1*P^n=1 by ring] at port
  exact Pipe.follow first (Pipe.follow port (.refl _))

theorem confirm_close (pf : 0<f) (rf : f%13=1) :
    t.start .confirm 0 ink (confirm (P^f) (P^f)) (joint (P^f) (P^f)) ⤳
      t.paid .three (3*f) := by
  let D := -1+2*(P^f)^2-(P^f)^3
  let B := joint (P^f) (P^f)
  have u : Fresh B := by simp (disch := omega) [Fresh,B,joint,mod_zero,zero_pow]
  have lead : P ∣ D- -1 := by simp (disch := omega) [D,mod_zero,zero_pow]
  have go : t.start .fork 1 H (P^(2*f)) (1+P^(3*f)) ⤳ t.paid .three (3*f) := by
    exact t.triple (by omega) (by omega) (fun h => by have := big h; omega)
      (advance_phase (by change (1+_)%13=2; omega))
  rw [show confirm (P^f) (P^f)=P^f*D by unfold confirm D; ring]
  have path := t.uninterrupted (q := .confirm) (i := 0) (j := 0) pf u lead
    (advance_phase (by change (0+_)%13=0; omega)) (by decide)
  have see := signal_head Chart.confirm 0 u.unit (unit_digit u lead) (by decide) (by decide)
  refine path.thenDo (fire (a := .mirror) see (by decide) (by decide) (by intro; rfl)
    ?_ ((t.start_here _ _ _ _ _).thenDo go) (fun h => by have := big h; omega))
  have first := cut_pulse (q := .confirm) (i := 0) (s := ink) (d := -ink)
    (t := ink) (U := P^(2*f)) (D := D) (B := B) (by unfold D B joint; rw [pow_mul']; ring)
  have port := Pipe.port_act (c := ink) (q := Chart.fork.atBit 1) (s := H) (h := 1)
    (by decide) (by decide) (P^(2*f)) B
  rw [show B+1*P^(2*f)=1+P^(3*f) by unfold B joint; rw [pow_mul',pow_mul' P 3]; ring] at port
  exact Pipe.follow first port

end Test
end Planar.Sieve
