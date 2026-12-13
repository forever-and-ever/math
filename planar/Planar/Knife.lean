import Planar.Gap

/-!
# A whole burst at once

The first blade changes the sign. Every further firing changes it back
and costs one beat. Clearing the geometric sum needs just one copy
of 1+Z^beat, regardless of the number of firings.
-/

namespace Planar.Shuttle.Scale
open Mortality Compiler Tape Sieve
noncomputable section

/-- Sign after the mandatory blade and j additional blades. -/
def flip (j : Nat) : Int := if j%2=0 then -1 else 1

/-- Exit data for a burst. The pulse is read at f, leaving r. -/
structure ExitAt (g : Scale) (z n k : Nat) (v d b : Int) (j f : Nat) (y r : Int)
    (p : Place) (l : Nat) : Prop where
  distance : k=f+j*beat
  high : 4*beat<f
  low : g.Tone y 1
  sum : g.echo beat*y=g.echo beat*b+(flip j*g.radix^f-g.radix^(k+beat))*v
  pulse : flip j*v=flip j*d*y+g.radix*r
  rule : Exit f (flip j*d) p
  less : l<n
  tail : g.Run z l p r y

variable {g : Scale} {z n k j f l : Nat} {v d b y r : Int} {p : Place}

theorem Pulse.neg (h : g.Pulse v d) : g.Pulse (-v) (-d) := by
  refine ⟨?_,neg_ne_zero.mpr h.nz,by rw [abs_neg]; exact h.small⟩
  rw [Tone,show -v- -d= -(v-d) by ring]
  exact dvd_neg.mpr h.tone

theorem Tone.minus (h : g.Tone b 1) (x : Int) (pos : 0<k) :
    g.Tone (b-g.radix^k*x) 1 := by
  rw [sub_eq_add_neg,← mul_neg]
  exact h.plus _ pos

theorem echo_ne (g : Scale) : g.echo beat≠0 :=
  unit_ne (echo_low (g := g) (k := beat) (by have := beat_pos; omega)).one

theorem Primed.burst (den : g.Tone b 1) (head : g.Pulse v d)
    (run : g.Primed z n (g.radix^k*v) b) :
    ∃ j f y r p l, g.ExitAt z n k v d b j f y r p l := by
  induction n using Nat.strong_induction_on generalizing k v d b with
  | h n ih =>
    obtain ⟨u,eq,tail⟩ := run
    have space : span≤k := by
      apply clearance (g := g) head.unit
      rw [eq,mul_left_comm]
      exact dvd_mul_right _ _
    have pos : 0<k := by unfold span at space; omega
    have low := den.minus v pos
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
      · rw [echo,pow_add,show flip 0= -1 by rfl]; ring
      · simpa only [show flip 0= -1 by rfl,neg_one_mul] using read
      · simpa only [show flip 0= -1 by rfl,neg_one_mul] using rule.2
    · have wait : t=2*beat+1 := by simpa [Delay,Wait] using delay
      have gap : k=f+beat := by unfold span at *; omega
      obtain ⟨j,m,y,s,p,l',next⟩ := ih l lt low head.neg out
      have sign : flip (j+1)= -flip j := by unfold flip; split_ifs <;> omega
      refine ⟨j+1,m,y,s,p,l',?_,next.high,next.low,?_,?_,?_,next.less.trans lt,next.tail⟩
      · rw [gap,next.distance,Nat.succ_mul,Nat.add_assoc]
      · have total := next.sum
        rw [← gap] at total
        rw [sign,pow_add g.radix k]
        unfold echo at total ⊢
        linear_combination total
      · rw [sign,neg_mul,neg_mul,← mul_neg,← mul_neg]; exact next.pulse
      · rw [sign,neg_mul,← mul_neg]; exact next.rule

theorem Primed.space (den : g.Tone b 1) (head : g.Pulse v d)
    (run : g.Primed z n (g.radix^k*v) b) : 4*beat<k := by
  obtain ⟨_,_,_,_,_,_,out⟩ := run.burst den head
  have := out.high; rw [out.distance]; omega

theorem ExitAt.single (out : g.ExitAt z n k v d b 0 f y r p l) :
    k=f ∧ y=b-g.radix^k*v ∧ -v= -d*y+g.radix*r ∧ Exit k (-d) p := by
  have eq : k=f := by simpa using out.distance
  subst f
  have sign : flip 0= -1 := rfl
  refine ⟨rfl,?_,by simpa only [sign,neg_one_mul] using out.pulse,
    by simpa only [sign,neg_one_mul] using out.rule⟩
  apply mul_left_cancel₀ g.echo_ne
  rw [out.sum,sign,echo,pow_add]; ring

end
end Planar.Shuttle.Scale
