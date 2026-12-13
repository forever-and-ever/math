import Planar.Margin

/-!
# A whole burst at once

Each reflection reverses the sign. Consecutive reflections are one beat
apart. Clearing the geometric sum needs just one copy
of 1+Z^beat, regardless of the number of applications.
-/

namespace Planar.Shuttle.Scale
open Mortality Compiler Tape Sieve
noncomputable section

/-- Sign after the mandatory reflection and j additional reflections. -/
def flip (j : Nat) : Int := if j%2=0 then -1 else 1

/-- Exit data for a burst. The pulse is read at f, leaving r. -/
structure ExitAt (g : Scale) (z n k : Nat) (v : R) (d : Int) (b : R) (j f : Nat) (y r : R)
    (p : Place) (l : Nat) : Prop where
  distance : k=f+j*beat
  high : 4*beat<f
  low : g.Tone y 1 20000
  sum : g.echo beat*y=g.echo beat*b+(flip j*g.radix^f-g.radix^(k+beat))*v
  pulse : flip j*v=flip j*d*y+g.radix*r
  rule : Exit f (flip j*d) p
  less : l<n
  tail : g.Run z l p r y

variable {g : Scale} {z n k j f l : Nat} {v b y r : R} {d : Int} {p : Place}

private theorem trace_burst (den : g.Margin b k) (head : g.Pulse v d)
    (run : g.Primed z n (g.radix^k*v) b) :
    ∃ j f y r p l, g.ExitAt z n k v d b j f y r p l := by
  induction n using Nat.strong_induction_on generalizing k v d b with
  | h n ih =>
    obtain ⟨u,eq,tail⟩ := run
    have space := room_at_reflection head eq
    have pos : 0<k := by unfold span at space; omega
    have low := (den.spend head pos).room
    obtain ⟨r,read⟩ := head.neg.tone.relative low
    have power : g.radix^(k-span)*(-v)= -u := by
      have same := congrArg Neg.neg eq
      rw [← mul_neg,← mul_neg] at same
      apply mul_left_cancel₀ (pow_ne_zero span g.radix_ne)
      rw [← mul_assoc,← pow_add,Nat.add_sub_of_le space,same]
    rw [← power] at tail
    rcases tail.seek low head.neg read with ⟨p,rule,l,lt,out⟩|⟨t,f,delay,dist,_,l,lt,out⟩
    · rw [Nat.add_sub_of_le space] at rule
      refine ⟨0,k,_,r,p,l,by simp,rule.1,low,?_,?_,?_,lt,out⟩
      · rw [echo,pow_add,show flip 0= -1 by rfl]; push_cast; ring
      · simpa only [show flip 0= -1 by rfl,Int.cast_neg,Int.cast_one,neg_one_mul] using read
      · simpa only [show flip 0= -1 by rfl,neg_one_mul] using rule.2
    · have wait : t=2*beat+1 := by simpa [Delay,Wait] using delay
      have gap : k=f+beat := by unfold span at dist space; omega
      obtain ⟨j,m,y,s,p,l',next⟩ := ih l lt (den.spend head (show f<k by have := beat_pos; omega)) head.neg out
      have sign : flip (j+1)= -flip j := by unfold flip; split_ifs <;> omega
      refine ⟨j+1,m,y,s,p,l',?_,next.high,next.low,?_,?_,?_,next.less.trans lt,next.tail⟩
      · rw [gap,next.distance,Nat.succ_mul,Nat.add_assoc]
      · have total := next.sum
        rw [← gap] at total
        rw [sign,Int.cast_neg,pow_add g.radix k]
        unfold echo at total ⊢
        linear_combination total
      · have e := next.pulse
        rw [sign,Int.cast_neg]
        rw [Int.cast_neg] at e
        linear_combination e
      · rw [sign,neg_mul,← mul_neg]; exact next.rule

theorem Primed.burst (den : g.Tone b 1) (head : g.Pulse v d)
    (run : g.Primed z n (g.radix^k*v) b) :
    ∃ j f y r p l, g.ExitAt z n k v d b j f y r p l :=
  trace_burst (den.margin k) head run

theorem Primed.space (den : g.Tone b 1) (head : g.Pulse v d)
    (run : g.Primed z n (g.radix^k*v) b) : 4*beat<k := by
  obtain ⟨_,_,_,_,_,_,out⟩ := run.burst den head
  have := out.high; rw [out.distance]; omega

theorem ExitAt.single (out : g.ExitAt z n k v d b 0 f y r p l) :
    k=f ∧ y=b-g.radix^k*v ∧ -v= -d*y+g.radix*r ∧ Exit k (-d) p := by
  have eq : k=f := by simpa using out.distance
  subst f
  have sign : flip 0= -1 := rfl
  refine ⟨rfl,?_,by simpa only [sign,Int.cast_neg,Int.cast_one,neg_one_mul] using out.pulse,
    by simpa only [sign,neg_one_mul] using out.rule⟩
  apply mul_left_cancel₀ g.echo_ne
  rw [out.sum,sign,echo,pow_add]; push_cast; ring

end
end Planar.Shuttle.Scale
