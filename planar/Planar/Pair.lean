import Planar.Collision

/-!
# The two-fifths route

Here the one at the fork is read by the gate. The next pulse can
itself be reflected. Even at the intended distances this gives a
different fraction, with its first wrong bit in position twelve.
-/

namespace Planar.Sieve.Test
open Mortality Compiler Tape Flow
variable (t : Test) {f j : Nat}

/-- Common numerator after the bit where the two routes diverge. -/
def pivotTail (x w : Int) := x+x^2-x*w-x^2*w-x^3*w

private theorem pair_close (pf : 0<f) (rf : f%13=1) :
    t.start .confirm 1 ink (-(P^f)^3) (1-P^f*P^f) ⤳ t.paid .two (2*f) := by
  let B := 1-P^f*P^f
  have fresh : Fresh B := by simp (disch := omega) [Fresh,B,mod_zero,zero_pow]
  have phase : ahead 1 (3*f-1)=3 := advance_phase (by change (1+_)%13=3; omega)
  have low : P ∣ (-1:Int)- -1 := by simp
  have scan := t.uninterrupted (q := .confirm) (by omega : 0<3*f) fresh low phase (by decide)
  rw [show P^(3*f)*(-1)= -(P^f)^3 by rw [pow_mul']; ring] at scan
  have see := signal_head Chart.confirm 3 fresh.unit (unit_digit fresh low) (by decide) (by decide)
  refine scan.thenDo (fire (a := .pair) see (by decide) (by decide) (by intro; rfl)
    ?_ (t.charge .two (2*f)) (fun h => by change 13≤3*f-1; have := big h; omega))
  have first := cut_pulse (q := .confirm) (i := 3) (s := ink) (d := -ink)
    (D := -1) (B := B) (t := -ink) (U := P^(2*f)) (by unfold B; rw [pow_mul']; ring)
  rw [← sub_eq_add_neg] at first
  have port := Pipe.port_act (c := -ink) (q := 0) (s := 1) (h := 1)
    (by decide) (by decide) (P^(2*f)) B
  rw [show B+1*P^(2*f)=1 by unfold B; rw [pow_mul']; ring] at port
  exact Pipe.follow first (Pipe.follow port (.refl _))

private theorem pair_late (rf : f%13=1) (lt : f<j) :
    t.start .confirm 0 ink (pivotTail (P^f) (P^j)) (1-P^f*P^j) ⤳ dead := by
  let x := P^f
  let w := P^j
  let E := x-w-x^2*w
  let B := 1-x*w
  let D := 1-P^(j-f)-x*w
  have pf : 0<f := by omega
  have e : E=P^f*D := by unfold E D x w; rw [factor lt.le]; ring
  have eq : pivotTail x w=P^f*(B+E) := by unfold pivotTail B E x; ring
  have u : Fresh B := by simp (disch := omega) [B,Fresh,x,w,mod_zero,zero_pow]
  have low : P ∣ E := by rw [e]; exact dvd_mul_of_dvd_left (power_hit pf) _
  have one : P ∣ D-1 := by simp (disch := omega) [D,x,w,mod_zero,zero_pow]
  have bad := t.minus_gain (D := -D) (A := -E) pf (u.sub low) (by rw [e]; ring)
    (by rw [show -D- -1= -(D-1) by ring]; exact dvd_neg.mpr one)
  refine (t.reflect (i := 0) pf u eq low (advance_phase (by change (0+_)%13=0; omega))
    bad False.elim).thenDo (Flow.left ?_ (Flow.refl _))
  exact t.block (j := 1) pf u e (advance_phase (by change (1+_)%13=1; omega)) one (by decide)

private theorem pair_more (rf : f%13=1) (rj : j%13=1) (lt : j<f) :
    t.start .confirm 1 ink (P^f-P^j-(P^f)^2*P^j) (1-P^f*P^j) ⤳ dead := by
  let e := f-j
  let x := P^f
  let w := P^j
  let B := 1-x*w
  let C := B-w*w
  let D := P^e-1-x^2
  have pj : 0<j := by omega
  have pe : 0<e := by unfold e; omega
  have re : e%13=0 := by unfold e; omega
  have b : Fresh B := by simp (disch := omega) [B,Fresh,x,w,mod_zero,zero_pow]
  have c : Fresh C := b.sub (dvd_mul_of_dvd_left (power_hit pj) w)
  have first : x=w*P^e := factor lt.le
  have step : D+B=P^e*C := by unfold D C B; rw [first]; ring
  have ne : P ∣ D- -1 := by simp (disch := omega) [D,e,x,mod_zero,zero_pow]
  refine t.intercept (D := D) (by decide) pj b ?_ (advance_phase (by change (1+_)%13=1; omega))
    ne step ?_ (t.no_bids ?_)
  · change x-w-x^2*w=w*D
    unfold D; rw [first]; ring
  · exact t.block (j := 1) pe b rfl (advance_phase (by change (2+_)%13=1; omega))
      (show P ∣ C-1 from c) (by decide)
  · intro k pk short rk
    by_cases flag : e<k
    · let W := -P^(2*j-(k+e))
      have gap : C=B+P^k*P^e*W := by
        unfold C W w
        rw [mul_neg,← pow_add P k,← pow_add P (k+e),Nat.add_sub_of_le (by omega : k+e≤2*j),pow_mul']
        ring
      exact t.missed pe (.inr (.inr re)) pk rk flag.ne b c
        (dvd_neg.mpr (power_hit (by omega))) gap step
    · exact t.negative_bid (d := 1) pk rk pe b step c (by omega)

private theorem pair_wrong (safe : t.Secure) (rf : f%13=1) (rj : j%13=1) (lt : j<f) :
    t.start .fork 0 H (-(P^f-P^j-(P^f)^2*P^j))
      (1-P^f*P^j-(P^f-P^j-(P^f)^2*P^j)) ⤳ dead := by
  let x := P^f
  let w := P^j
  let B := 1-x*w-(x-w-x^2*w)
  let e := f-j
  have pj : 0<j := by omega
  have pe : 0<e := by unfold e; omega
  have re : e%13=0 := by unfold e; omega
  have first : x=w*P^e := factor lt.le
  have b : Fresh B := by simp (disch := omega) [B,x,w,Fresh,mod_zero,zero_pow]
  have eq : -(x-w-x^2*w)=P^j*(B+(-P^e+w*(-1+P^e+x*P^e+x-x^2))) := by
    change _=w*_
    unfold B; rw [first]; ring
  rcases lt_or_gt_of_ne (show e≠j by omega) with before|after
  · let D := -1+P^(j-e)*(-1+P^e+x*P^e+x-x^2)
    exact t.wrong_exit (D := D) safe pj b (by rw [eq]; unfold D B x w; rw [factor before.le]; ring)
      pe (.inl ⟨rfl,.inl re⟩)
      (by simp (disch := omega) [D,mod_zero,zero_pow])
  · let D := -P^(e-j)+(-1+P^e+x*P^e+x-x^2)
    exact t.wrong_exit (D := D) safe pj b (by rw [eq]; unfold D w; rw [factor after.le]; ring)
      pj (.inl ⟨rfl,.inr rj⟩)
      (by simp (disch := omega) [D,x,mod_zero,zero_pow])

theorem pair (safe : t.Secure) (rf : f%13=1) (rj : j%13=1) :
    t.start .confirm 0 ink (pivotTail (P^f) (P^j)) (1-P^f*P^j) ⤳
      check (f=j) (t.paid .two (2*f)) := by
  have pf : 0<f := by omega
  rcases lt_trichotomy f j with lt|rfl|lt
  · rw [failed lt.ne]
    exact t.pair_late rf lt
  · rw [passed rfl]
    let x := P^f
    let B := 1-x*x
    let E := -x^3
    have b : Fresh B := by simp (disch := omega) [Fresh,B,x,mod_zero,zero_pow]
    have low : P ∣ E := by simp (disch := omega) [E,x,mod_zero,zero_pow]
    have eq : pivotTail x x=P^f*(B+E) := by unfold pivotTail B E x; ring
    have bad : t.start .fork 0 H (-E) (B-E) ⤳ dead := by
      have u : Fresh (B-E) := b.sub low
      refine t.wrong_exit (D := 1-x) safe (by omega : 0<3*f) u ?_ (by omega : 0<2*f)
        (.inr ⟨rfl,by omega⟩) ?_
      · unfold B E x; rw [pow_mul',pow_mul' P 2]; ring
      · exact Fresh.sub (B := 1) (by simp [Fresh]) (power_hit pf)
    exact (t.reflect (i := 0) pf b eq low (advance_phase (by change (0+_)%13=0; omega))
      bad False.elim).thenDo (Flow.left (t.pair_close pf rf) (Flow.refl _))
  · rw [failed lt.ne']
    let x := P^f
    let w := P^j
    let B := 1-x*w
    let E := x-w-x^2*w
    have b : Fresh B := by simp (disch := omega) [Fresh,B,x,w,mod_zero,zero_pow]
    have low : P ∣ E := by simp (disch := omega) [E,x,w,mod_zero,zero_pow]
    have eq : pivotTail x w=P^f*(B+E) := by unfold pivotTail B E x; ring
    exact (t.reflect (i := 0) pf b eq low (advance_phase (by change (0+_)%13=0; omega))
      (t.pair_wrong safe rf rj lt) False.elim).thenDo (Flow.left (t.pair_more rf rj lt) (Flow.refl _))

end Planar.Sieve.Test
