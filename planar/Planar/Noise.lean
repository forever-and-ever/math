import Planar.Jam

/-!
# Detecting an extra copy of a reflection

A burst gives a pulse followed by a geometric series of corrections,
one beat apart. Except at an intended cancellation, the first correction
is still visible. The checker cannot consume it.
-/

namespace Planar.Shuttle.Scale
open Mortality Compiler Tape Sieve
noncomputable section
variable {g : Scale} {z n k a f j l : Nat} {v b r t y : R} {d : Int} {p : Place}

/-- The only destinations at a reserved gap. -/
def Landing (k : Nat) (p : Place) :=
  p=front ∨ p=.read .home 1 ∨ (Timer k ∧ p=.read (.cycle .reflection) 1)

theorem Landing.of_home (tag : a%41=12) (e : Exit a d p) (k : Nat) : Landing k p := by
  rcases e.home tag with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)

theorem ExitAt.timer {long : Bool} (out : g.ExitAt z n k v d b j f y r p l)
    (tag : k%41=fee long%41) : f=fee long ∧ p=.read (.cycle .reflection) 1 := by
  have := timing out
  exact out.rule.timer (by omega : f%41=fee long%41)

theorem ExitAt.once (out : g.ExitAt z n k v d b j f y r p l) (clock : Timer k) :
    j=0 ∧ p=.read (.cycle .reflection) 1 := by
  have eq : f=k ∧ p=.read (.cycle .reflection) 1 := by
    rcases clock with rfl|rfl <;> exact out.timer rfl
  have dist := out.distance
  have := beat_pos
  exact ⟨(Nat.mul_eq_zero.mp (show j*beat=0 by omega)).resolve_right (by omega),eq.2⟩

private theorem noise (land : Landing a p) (large : 4*beat<a)
    (pos : 0<k) (near : k≤2*beat) (pulse : g.Speck t)
    (eq : g.radix*r=g.radix^a*(-1+g.radix^k*t)) (div : g.Tail a (b-1) 20)
    (run : g.Run z n p r b) : False := by
  have wide : 0<a := by omega
  have den : g.Tone b 1 := div.den wide (by norm_num)
  let u := -1+g.radix^k*t
  have head : g.Pulse u (-1) := by
    refine ⟨?_,by decide,by decide⟩
    simpa only [Int.cast_neg,Int.cast_one,u] using
      (Tone.from_tail (g := g) (d := -1) pos (pulse.light.trans (by norm_num : (11:R)≤10000)))
  have fault {q : Mode} (spot : q=.entry ∨ q=.home) (tail : g.Run z n (.read q 1) r b) :
      False := by
    obtain ⟨s,line⟩ := head.tone.relative den
    rcases tail.scan wide den head line eq with ⟨w,sig,i,_,next⟩|⟨_,_,ask,_⟩
    · have out : ∃ j, w=.read j 1 := by
        rcases spot with rfl|rfl
        · exact ⟨_,sig.2.2.2⟩
        · exact ⟨_,sig.2.2⟩
      obtain ⟨_,rfl⟩ := out
      obtain ⟨c,hc,light⟩ := div.weaken (show k+1≤a by omega)
      refine next.jam pos near pulse den (light.trans (by norm_num)) ?_
      unfold u at line
      push_cast at line
      linear_combination -line+hc
    · rcases spot with rfl|rfl <;> simp [Delay,Wait] at ask
  rcases land with rfl|rfl|⟨clock,rfl⟩
  · exact fault (.inl rfl) run
  · exact fault (.inr rfl) run
  · obtain ⟨_,_,start⟩ := run.cut wide den head eq
    obtain ⟨_,_,_,_,_,_,out⟩ := start.burst den head
    obtain ⟨rfl,rfl⟩ := out.once clock
    obtain ⟨rfl,rfl,line,_⟩ := out.single
    have small : g.Tail a (b-g.radix^a*u-1) 121 := by
      rw [sub_right_comm]
      exact div.sub ⟨u,rfl,head.light⟩ (by norm_num)
    obtain ⟨c,hc,light⟩ := small.weaken (show k+1≤a by omega)
    refine out.tail.jam pos near pulse.neg (small.den wide (by norm_num)) (v := -c)
      (by rw [abs_neg]; exact light.trans (by norm_num)) ?_
    unfold u at hc line
    push_cast at line
    linear_combination -line-hc

theorem flip_sign (j : Nat) : flip j=1 ∨ flip j= -1 := by unfold flip; split <;> simp

theorem ExitAt.noise (out : g.ExitAt z n k d d b j f y r p l)
    (sign : d=1 ∨ d= -1) (land : Landing a p) (large : 4*beat<a)
    {q : Nat} (pos : 0<q) (near : q≤2*beat) (pulse : g.Speck t)
    (eq : g.radix*r=g.radix^a*(-1+g.radix^q*t)) : False := by
  refine Scale.noise land large pos near pulse eq ?_ out.tail
  have proof := out.pulse
  have mag : |-1+g.radix^q*t|≤20 :=
    cap_add (show |(-1:R)|≤1 by norm_num)
      (cap_mul (g.power _) pulse.light (show (1:R)*11≤11 by norm_num)) (by norm_num)
  rcases sign with rfl|rfl <;> rcases flip_sign j with h|h <;> rw [h] at proof <;>
    push_cast at proof
  · exact ⟨-(-1+g.radix^q*t),by rw [mul_neg,← eq]; linear_combination -proof,by rw [abs_neg]; exact mag⟩
  · exact ⟨-1+g.radix^q*t,by rw [← eq]; linear_combination proof,mag⟩
  · exact ⟨-1+g.radix^q*t,by rw [← eq]; linear_combination proof,mag⟩
  · exact ⟨-(-1+g.radix^q*t),by rw [mul_neg,← eq]; linear_combination -proof,by rw [abs_neg]; exact mag⟩

/-- Extra reflections produce a pulse one beat too close. The old denominator
may have a remote term; the estimate only uses its initial blank run. -/
theorem ExitAt.lone (out : g.ExitAt z n k d d b j f y r p l) (sign : d=1 ∨ d= -1)
    (land : Landing f p) (quiet : g.Tail (f+beat+1) (b-1) 1) : j=0 := by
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
      rw [h] at pulse sum ⊢ <;> push_cast at pulse sum ⊢
    · linear_combination -(1+g.radix^beat)*pulse-sum
    · linear_combination -(1+g.radix^beat)*pulse+sum
    · linear_combination -(1+g.radix^beat)*pulse+sum
    · linear_combination -(1+g.radix^beat)*pulse-sum
  have diff : g.Tail (f+beat+1) (g.radix*r+g.radix^f-g.radix^(f+beat)) 10 := by
    have one : |(flip j:R)|≤1 := by rcases flip_sign j with h|h <;> rw [h] <;> norm_num
    have digit : |(d:R)|≤1 := by rcases sign with rfl|rfl <;> norm_num
    have mult : |-(flip j*d:R)*g.echo beat|≤2 := by
      rw [abs_mul,abs_neg,abs_mul]
      have e : |g.echo beat|≤2 := cap_add cap_one (g.power _) (by norm_num)
      exact (mul_le_mul (mul_le_mul one digit (abs_nonneg _) (by norm_num)) e
        (abs_nonneg _) (by norm_num)).trans (by norm_num)
    refine Tail.cancel (a := 4) ?_ (by norm_num)
    rw [eq]
    have mid : g.Tail (f+beat+1) (flip j*g.radix^(k+beat)) 1 :=
      (Tail.power (by omega)).mul one (by norm_num)
    exact ((quiet.mul mult (show (1:R)*2≤2 by norm_num)).add mid
      (show (2:R)+1≤3 by norm_num)).sub (Tail.power (by have := beat_pos; omega)) (by norm_num)
  obtain ⟨c,line,low⟩ := diff
  have lead : g.Speck (1+g.radix^1*c) :=
    ⟨1,.inl rfl,c,by rw [Int.cast_one,add_sub_cancel_left],low⟩
  refine out.noise sign land out.high (by have := beat_pos; omega : 0<beat) (by omega) lead ?_
  rw [pow_add,pow_add] at line
  linear_combination line

end
end Planar.Shuttle.Scale
