import Planar.Jam

/-!
# Detecting an extra copy of a blade

A burst gives a pulse followed by a geometric series of corrections,
one beat apart. Except at an intended cancellation, the first correction
is still visible. The checker cannot consume it.
-/

namespace Planar.Shuttle.Scale
open Mortality Compiler Tape Sieve
noncomputable section
variable {g : Scale} {z n k a f j l : Nat} {v d b r t y : Int} {p : Place}

/-- The only destinations at a reserved gap. -/
def Landing (k : Nat) (p : Place) :=
  p=front ∨ p=.read .home 1 ∨ (Timer k ∧ p=.read (.cycle .blade) 1)

theorem Landing.of_home (tag : a%41=12) (e : Exit a d p) (k : Nat) : Landing k p := by
  rcases e.home tag with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)

theorem ExitAt.timer {long : Bool} (out : g.ExitAt z n k v d b j f y r p l)
    (tag : k%41=fee long%41) : f=fee long ∧ p=.read (.cycle .blade) 1 := by
  have := timing out
  exact out.rule.timer (by omega : f%41=fee long%41)

theorem ExitAt.once (out : g.ExitAt z n k v d b j f y r p l) (clock : Timer k) :
    j=0 ∧ p=.read (.cycle .blade) 1 := by
  have eq : f=k ∧ p=.read (.cycle .blade) 1 := by
    rcases clock with rfl|rfl <;> exact out.timer rfl
  have dist := out.distance
  have := beat_pos
  exact ⟨(Nat.mul_eq_zero.mp (show j*beat=0 by omega)).resolve_right (by omega),eq.2⟩

private theorem noise (land : Landing a p) (large : 4*beat<a)
    (pos : 0<k) (near : k≤2*beat) (pulse : g.Pulse t d)
    (eq : g.radix*r=g.radix^a*(-1+g.radix^k*t)) (div : g.radix^a ∣ b-1)
    (run : g.Run z n p r b) : False := by
  have wide : 0<a := by omega
  have den : g.Tone b 1 := (dvd_pow_self _ wide.ne').trans div
  let u := -1+g.radix^k*t
  have head : g.Pulse u (-1) := ⟨(Pulse.negative g).tone.plus t pos,by decide,by decide⟩
  have fault {q : Mode} (spot : q=.entry ∨ q=.home) (tail : g.Run z n (.read q 1) r b) :
      False := by
    obtain ⟨s,line⟩ := head.tone.relative den
    rcases tail.scan wide den head line eq with ⟨w,sig,i,_,next⟩|⟨_,_,ask,_⟩
    · have out : ∃ j, w=.read j 1 := by
        rcases spot with rfl|rfl
        · exact ⟨_,sig.2.2.2⟩
        · exact ⟨_,sig.2.2⟩
      obtain ⟨_,rfl⟩ := out
      obtain ⟨c,hc⟩ := (pow_dvd_pow g.radix (show k+1≤a by omega)).trans div
      exact next.jam pos near pulse den (v := c) (by unfold u at line; omega)
    · rcases spot with rfl|rfl <;> simp [Delay,Wait] at ask
  rcases land with rfl|rfl|⟨clock,rfl⟩
  · exact fault (.inl rfl) run
  · exact fault (.inr rfl) run
  · obtain ⟨_,_,start⟩ := run.cut wide den head eq
    obtain ⟨_,_,_,_,_,_,out⟩ := start.burst den head
    obtain ⟨rfl,rfl⟩ := out.once clock
    obtain ⟨rfl,rfl,line,_⟩ := out.single
    have small : g.radix^(k+1) ∣ b-g.radix^a*u-1 := by
      rw [sub_right_comm]
      exact (pow_dvd_pow g.radix (show k+1≤a by omega)).trans (dvd_sub div (dvd_mul_right _ _))
    obtain ⟨c,hc⟩ := small
    apply out.tail.jam pos near pulse.neg out.low (v := -c)
    rw [mul_neg,mul_neg]
    unfold u at hc line
    omega

theorem flip_sign (j : Nat) : flip j=1 ∨ flip j= -1 := by unfold flip; split <;> simp

theorem ExitAt.noise (out : g.ExitAt z n k d d b j f y r p l)
    (sign : d=1 ∨ d= -1) (land : Landing a p) (large : 4*beat<a)
    {q : Nat} (pos : 0<q) (near : q≤2*beat) {e : Int} (pulse : g.Pulse t e)
    (eq : g.radix*r=g.radix^a*(-1+g.radix^q*t)) : False := by
  refine Scale.noise land large pos near pulse eq ?_ out.tail
  have proof := out.pulse
  rcases sign with rfl|rfl <;> rcases flip_sign j with h|h <;> rw [h] at proof
  · exact ⟨-(-1+g.radix^q*t),by rw [mul_neg,← eq]; omega⟩
  · exact ⟨-1+g.radix^q*t,by rw [← eq]; omega⟩
  · exact ⟨-1+g.radix^q*t,by rw [← eq]; omega⟩
  · exact ⟨-(-1+g.radix^q*t),by rw [mul_neg,← eq]; omega⟩

/-- Extra blades produce a pulse one beat too close. The old denominator
may have a remote term; the estimate only uses its initial blank run. -/
theorem ExitAt.lone (out : g.ExitAt z n k d d b j f y r p l) (sign : d=1 ∨ d= -1)
    (land : Landing f p) (quiet : g.radix^(f+beat+1) ∣ b-1) : j=0 := by
  by_contra extra
  have far : f<k := by
    have steps := Nat.mul_le_mul_right beat (show 1≤j by omega)
    have := beat_pos
    rw [out.distance]; omega
  have pulse := out.pulse
  have sum := out.sum
  have eq : g.echo beat*(g.radix*r+g.radix^f-g.radix^(f+beat)) =
      -(flip j*d)*g.echo beat*(b-1)+flip j*g.radix^(k+beat)-g.radix^(f+beat+beat) := by
    rw [pow_add g.radix (f+beat),pow_add g.radix f]
    unfold echo at sum ⊢
    rcases sign with rfl|rfl <;> rcases flip_sign j with h|h <;>
      rw [h] at pulse sum ⊢
    · linear_combination -(1+g.radix^beat)*pulse-sum
    · linear_combination -(1+g.radix^beat)*pulse+sum
    · linear_combination -(1+g.radix^beat)*pulse+sum
    · linear_combination -(1+g.radix^beat)*pulse-sum
  have div : g.radix^(f+beat+1) ∣ g.radix*r+g.radix^f-g.radix^(f+beat) := by
    apply echo_cancel
    rw [eq]
    exact dvd_sub (dvd_add (dvd_mul_of_dvd_right quiet _)
      (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _))
      (pow_dvd_pow _ (by have := beat_pos; omega))
  obtain ⟨c,line⟩ := div
  have lead : g.Pulse (1+g.radix^1*c) 1 :=
    ⟨g.first.plus c (by decide),by decide,by decide⟩
  apply out.noise sign land out.high (by have := beat_pos; omega : 0<beat) (by omega) lead
  rw [pow_add,pow_add] at line
  linear_combination line

end
end Planar.Shuttle.Scale
