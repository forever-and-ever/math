import Planar.Pulse

/-!
# Two fifths

The fork writes a one over a zero on the pair calendar. The two
remaining distances must be equal. If the positive pulse comes first,
its deletion still leaves a negative pulse at a forbidden position.
-/

namespace Planar.Sieve

open Mortality Compiler Tape Flow

theorem unit_digit {B D d : Int} (fresh : Fresh B) (lead : P ∣ D-d) :
    P ∣ ink*D-ink*d*B := by
  rw [mul_assoc ink d B,← mul_sub]
  exact dvd_mul_of_dvd_right (fresh.same lead) _

/-- The packet at the fork. Here x and w stand for positive powers
of the radix; the two arithmetic pulses have negative sign. -/
def left (x w : Int) := -x+x^2-x*w+x^2*w-x^3*w

/-- Denominator shared by the two choices. -/
def right (x w : Int) := 1+x-x^2-x^2*w+x^3*w

namespace Test
variable (t : Test) {f j : Nat}

private theorem pair_close (pf : 0<f) (rf : f%13=1) :
    t.start .pair 1 ink (P^f*P^f*P^f) (1-P^f*P^f) ⤳ t.paid .two (2*f) := by
  let B := 1-P^f*P^f
  have fresh : Fresh B := by simp (disch := omega) [Fresh,B,mod_zero,zero_pow]
  have phase : ahead 1 (3*f-1)=3 := advance_phase (by change (1+_)%13=3; omega)
  have scan := t.quiet (q := .pair) (by decide) ink (by omega : 0<3*f) fresh.unit
    (D := 1) (A := P^f*P^f*P^f) (by rw [pow_mul']; ring) phase
  have see := signal_head Chart.pair 3 fresh.unit (unit_digit fresh (D := 1) (d := 1)
    (by simp)) (by decide) (by decide)
  refine scan.thenDo (fire (a := .pair) see (by decide) (by decide) (by intro; rfl)
    ?_ (t.charge .two (2*f)) (fun h => by have := big h; omega))
  have first := cut_pulse (q := .pair) (i := 3) (s := ink) (d := ink)
    (D := 1) (B := B) (t := ink) (U := P^(2*f)) (by unfold B; rw [pow_mul']; ring)
  have port := Pipe.port_act (c := ink) (q := 0) (s := 1) (h := 1)
    (by decide) (by decide) (P^(2*f)) B
  rw [show B+1*P^(2*f)=1 by unfold B; rw [pow_mul']; ring] at port
  exact Pipe.follow first (Pipe.follow port (.refl _))

private theorem pair_late (pf : 0<f) (rf : f%13=1) (lt : f<j) :
    t.start .pair 1 ink (-P^f+P^j+P^f*P^f*P^j) (1-P^f*P^j) ⤳ dead := by
  let D := -1+P^(j-f)+P^f*P^j
  have fresh : Fresh (1-P^f*P^j) := by simp (disch := omega) [Fresh,mod_zero,zero_pow]
  refine t.mute (j := 1) (q := .pair) (by decide) pf fresh.unit (D := D) ?_
    (advance_phase (by change (1+_)%13=1; omega))
    (unit_digit fresh (d := -1) ?_) (by decide) (by decide) (by decide)
  · unfold D
    rw [factor lt.le]; ring
  · simp (disch := omega) [D,mod_zero,zero_pow]

private theorem pair_early (pj : 0<j) (rf : f%13=1) (rj : j%13=1) (lt : j<f) :
    t.start .pair 1 ink (-P^f+P^j+P^f*P^f*P^j) (1-P^f*P^j) ⤳ dead := by
  let B := 1-P^f*P^j
  let D := -P^(f-j)+1+P^f*P^f
  let R := -P^(f-j)+P^f*P^f+P^f*P^j
  have fresh : Fresh B := by simp (disch := omega) [Fresh,B,mod_zero,zero_pow]
  have arrive : -P^f+P^j+P^f*P^j*P^f=P^j*D := by unfold D; rw [factor lt.le]; ring
  rw [show P^f*P^f*P^j=P^f*P^j*P^f by ring]
  have scan := t.quiet (q := .pair) (by decide) ink pj fresh.unit arrive
    (i := 1) (j := 1) (advance_phase (by change (1+_)%13=1; omega))
  have see := signal_head Chart.pair 1 fresh.unit
    (unit_digit fresh (d := 1) (D := D) (by simp (disch := omega) [D,mod_zero,zero_pow]))
    (by decide) (by decide)
  have move := cut_change (q := .pair) (i := 1) (b := true) (d := ink)
    (s := ink) (D := D) (B := B) (t := ink) (U := R)
    (by decide) (by unfold D R B; ring)
  refine scan.thenDo ((t.erase (b := true) _ see (by decide) (by decide) move).thenDo ?_)
  change t.start .pair 2 ink R B ⤳ dead
  let E := -1+P^j*P^f+P^j*P^j
  refine t.mute (q := .pair) (j := 1) (by decide) (by omega : 0<f-j)
    fresh.unit (D := E) ?_ (advance_phase (by change (2+_)%13=1; omega))
    (unit_digit fresh (d := -1) ?_) (by decide) (by decide) (by decide)
  · unfold R E; rw [factor lt.le]; ring
  · simp (disch := omega) [E,mod_zero,zero_pow]

theorem pair (pf : 0<f) (pj : 0<j) (rf : f%13=1) (rj : j%13=1) :
    t.start .pair 0 (-ink) (left (P^f) (P^j)) (1-P^f*P^j) ⤳
      check (f=j) (t.paid .two (2*f)) := by
  let B := 1-P^f*P^j
  let D := -1+P^f-P^j+P^f*P^j-(P^f)^2*P^j
  let U := -P^f+P^j+P^f*P^f*P^j
  have fresh : Fresh B := by simp (disch := omega) [Fresh,B,mod_zero,zero_pow]
  have arrive : left (P^f) (P^j)=P^f*D := by unfold left D; ring
  have scan := t.quiet (q := .pair) (by decide) (-ink) pf fresh.unit arrive
    (i := 0) (j := 0) (advance_phase (by change (0+_)%13=0; omega))
  have digit : P ∣ -ink*D-ink*1*B := by
    simp (disch := omega) [D,B,mod_zero,zero_pow]
  have see := signal_head Chart.pair 0 fresh.unit (d := 1) digit (by decide) (by decide)
  have move := cut_change (q := .pair) (i := 0) (b := true) (d := ink)
    (s := -ink) (D := D) (B := B) (t := ink) (U := U)
    (by decide) (by unfold D B U; ring)
  refine scan.thenDo ((t.erase (b := true) _ see (by decide) (by decide) move).thenDo ?_)
  change t.start .pair 1 ink U B ⤳ _
  rcases lt_trichotomy f j with lt|eq|gt
  · rw [failed lt.ne]; exact t.pair_late pf rf lt
  · subst j
    rw [passed rfl,show U=P^f*P^f*P^f by unfold U; ring]
    exact t.pair_close pf rf
  · rw [failed gt.ne']; exact t.pair_early pj rf rj gt

end Test
end Planar.Sieve
