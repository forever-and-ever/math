import Planar.Decoy

/-!
# A choice at the second position

An ordinary one leaves the denominator unchanged. Reading that one
together with its preceding four bits adds the numerator to the
denominator. These are precisely the two fifths calculations.
-/

namespace Planar.Sieve.Test
open Mortality Compiler Tape Flow
variable (t : Test) {f j : Nat}

/-- The two possible charges after both guesses. -/
def fifths (t : Test) (f : Nat) :=
  fork (t.paid .two (2*f)) (t.paid .three (3*f))

theorem fifths_big {t : Test} (win : (t.fifths f).succeeds) : 8≤f := by
  rcases win with win|win <;> have := big win <;> omega

private theorem plain (rf : f%13=1) (rj : j%13=1) :
    t.start .fork 2 ink (left (P^f) (P^j)) (right (P^f) (P^j)) ⤳
      check (f=j) (t.paid .three (3*f)) := by
  let D := -1+P^f-P^j+P^f*P^j-(P^f)^2*P^j
  let B := right (P^f) (P^j)
  let U := confirm (P^f) (P^j)
  have u : Fresh B := by simp (disch := omega) [Fresh,B,right,mod_zero,zero_pow]
  have low : P ∣ D- -1 := by simp (disch := omega) [D,mod_zero,zero_pow]
  have scan := t.quiet (q := .fork) (i := 2) (j := 2) (by decide) ink (by omega : 0<f)
    u.unit (D := D) (A := left (P^f) (P^j)) (by unfold left D; ring)
    (advance_phase (by change (2+_)%13=2; omega))
  have see := signal_head Chart.fork 2 u.unit (unit_digit u low) (by decide) (by decide)
  refine scan.thenDo (fire (a := .arm) see (by decide) (by decide) (by intro; rfl) ?_
    ((t.start_here _ _ _ _ _).thenDo (t.confirmation rf rj))
    (fun h => by have := big h.2; omega))
  have first := cut_pulse (q := .fork) (i := 2) (s := ink) (d := -ink) (t := -ink)
    (D := D) (B := B) (U := U) (by unfold D B U right confirm; ring)
  have port := Pipe.port_act (c := -ink) (q := Chart.guess.atBit 0) (s := ink) (h := 1)
    (by decide) (by decide) U B
  rw [show B+1*U=joint (P^f) (P^j) by unfold B U right confirm joint; ring] at port
  exact Pipe.follow first port

theorem pivot (rf : f%13=1) (rj : j%13=1) :
    t.start .fork 0 ink ((P^f)^2-(P^f)^3*P^j) (right (P^f) (P^j)) ⤳
      check (f=j) (t.fifths f) := by
  let D := 1-P^f*P^j
  let B := right (P^f) (P^j)
  let U := left (P^f) (P^j)
  have u : Fresh B := by simp (disch := omega) [Fresh,B,right,mod_zero,zero_pow]
  have low : P ∣ D-1 := by simp (disch := omega) [D,mod_zero,zero_pow]
  have scan := t.quiet (q := .fork) (i := 0) (j := 1) (by decide) ink (by omega : 0<2*f)
    u.unit (D := D) (A := (P^f)^2-(P^f)^3*P^j) (by unfold D; rw [pow_mul']; ring)
    (advance_phase (by change (0+_)%13=1; omega))
  have see := signal_head Chart.fork 1 u.unit (unit_digit u low) (by decide) (by decide)
  have step : ink*D=ink*B+ink*U := by unfold D B U left right; ring
  have one := cut_change (q := .fork) (i := 1) (b := true) (d := ink) (by decide) step
  have onePath := (t.lane_same .fork 2 0 one).thenDo (t.plain rf rj)
  have two : SameLine ((Key.twins.fire t.board).act (signal .fork 1 ink D B 0))
      (wire (Chart.pair.atBit 0) (-ink) U (1-P^f*P^j)) := by
    have port := Pipe.port_act (c := ink) (q := Chart.pair.atBit 0) (s := -ink) (h := 1)
      (by decide) (by decide) U B
    rw [show B+1*U=1-P^f*P^j by unfold B U left right; ring] at port
    exact Pipe.follow (cut_pulse (q := .fork) (i := 1) step) port
  have twoPath := (t.same [] two).thenDo ((t.start_here .pair _ _ _ _).thenDo
    (t.pair (by omega) (by omega) rf rj))
  refine scan.thenDo ⟨?_,?_⟩
  · rintro n ⟨h,hist,hit⟩
    obtain ⟨a,mem,m,lt,tail⟩ := hit.options hist see
      (as := [.one,.twins]) (by decide)
    rcases List.mem_cons.mp mem with rfl|next
    · rw [show Key.one=Key.bit true from rfl,Key.bit_act,Key.bit_record] at tail
      have win := onePath.1 n ⟨_,hist.push (b := true) (by decide),tail.weaken lt.le⟩
      exact ⟨win.1,.inr win.2⟩
    · obtain rfl : a=.twins := List.mem_singleton.mp next
      have win := twoPath.1 n (tail.weaken lt.le)
      exact ⟨win.1,.inl win.2⟩
  · rintro ⟨same,win⟩ h clean
    have size := fifths_big win
    rcases win with pair|triple
    · exact prepend (a := .twins) (clean.has (by omega) (by decide)) (twoPath.2 ⟨same,pair⟩)
    · exact write true (onePath.2 ⟨same,triple⟩ _ (Chart.clean_zero _ _ _))

end Planar.Sieve.Test
