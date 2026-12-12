import Planar.Collision

/-!
# Between two periodic pulses

If the isolated pulse will come first, it cannot be read on its own.
A split before it forces two equalities. They place the isolated pulse
at twice the chosen distance and the periodic one at three times it.
-/

namespace Planar.Sieve.Test
open Mortality Compiler Tape Flow

/-- There are at most four ordinary markers before the decisive one. -/
def Orbit (i : Phase) := i.val=0 ∨ i.val=3 ∨ i.val=6 ∨ i.val=9 ∨ i.val=12

/-- A pair of negative pulses. Only the second repeats. -/
def echo (a b : Nat) := -P^a*(1-P^b)-P^b

variable (t : Test) {i : Phase} {a b f j : Nat}

private theorem select_fifths (pf : 0<f) (rf : f%13=1) (rb : b%13=3)
    (pj : 0<j) (size : a=f+j) (pos : (i.val+a)%13=2) (place : Orbit i) (lt : a<b) :
    t.leave ink (-1+P^b-P^(b-a)) (1-P^b) f ⤳
      check (a=2*(b-a) ∧ f=b-a) (t.fifths (b-a)) := by
  have re : EchoPosition (b-a) := by unfold Orbit at place; unfold EchoPosition; omega
  have choose := t.compare pf (e := b-a) (b := b) (by omega) (by omega) rf re
    (out := check (f=j) (t.fifths f)) (fun _ h => fifths_big h.2)
  have strike : t.leave ink (-1+P^b-P^(b-a)) (1-P^b) f ⤳
      check (f=b-a) (check (f=j) (t.fifths f)) := by
    refine choose ?_
    intro same
    have rj : j%13=1 := by omega
    rw [← same,show P^b=(P^f)^2*P^j by rw [← pow_mul',← pow_add,show 2*f+j=b by omega]]
    rw [show clash (P^f) (P^f) ((P^f)^2*P^j)=(P^f)^2-(P^f)^3*P^j by unfold clash; ring,
      show chamber (P^f) (P^f) ((P^f)^2*P^j)=right (P^f) (P^j) by unfold chamber right; ring]
    exact t.pivot rf rj
  by_cases tie : f=b-a
  · rw [← tie,show (a=2*f ∧ f=f)=(f=j) by exact propext (by omega)]
    rw [passed tie,← tie] at strike
    exact strike
  · rw [failed tie] at strike
    rw [failed (show ¬(a=2*(b-a) ∧ f=b-a) by omega)]
    exact strike

theorem isolated (pa : 0<a) (rb : b%13=3) (pos : (i.val+a)%13=2)
    (place : Orbit i) (lt : a<b) :
    t.start .guess i ink (echo a b) (1-P^b) ⤳
      check (a=2*(b-a)) (t.fifths (b-a)) := by
  let D := -1+P^b-P^(b-a)
  have u := power_unit b (by omega)
  have low : P ∣ D- -1 := by simp (disch := omega) [D,mod_zero,zero_pow]
  have fresh : Fresh (1-P^b) := by simp [Fresh,power_hit (by omega : 0<b)]
  have scan := t.unfold_scan .guess ink pa u (D := D) (A := echo a b)
    (i := i) (j := 1) (by unfold D echo; rw [factor lt.le]; ring)
    (advance_phase (by change (i.val+_)%13=1; omega))
  refine scan.thenDo ⟨?_,?_⟩
  · rintro n (endAt|⟨k,early,slot,hit⟩)
    · have see := signal_head Chart.guess 1 u (unit_digit fresh low) (by decide) (by decide)
      exact False.elim ((t.blocked _ see (by decide)).1 n endAt)
    · have landing : (i.val+k)%13=0 := congrArg Fin.val (Chart.slots slot).2
      have path := t.select_fifths (f := a-1-k) (by omega) (by omega) rb
        (by omega : 0<k+1) (by omega) pos place lt
      obtain ⟨⟨ok,_⟩,win⟩ := path.1 n hit
      exact ⟨ok,win⟩
  · rintro ⟨choice,win⟩
    have high : 8≤b-a := fifths_big win
    have home : i.val=0 := by omega
    refine .inr ⟨b-a-1,by omega,by omega,?_,?_⟩
    · have aligned : ahead i (b-a-1)=0 := advance_phase (by change (i.val+_)%13=0; omega)
      rw [aligned]; rfl
    · rw [show a-1-(b-a-1)=b-a by omega]
      have path := t.select_fifths (f := b-a) (by omega) (by omega) rb
        (by omega : 0<b-a) (by omega) pos place lt
      exact path.2 ⟨⟨choice,rfl⟩,win⟩

end Planar.Sieve.Test
