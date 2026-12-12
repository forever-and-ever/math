import Planar.Engrave

/-!
# Delivering one instruction

A word begins with one or two sixes. Multiplication by 5/2 or 5/3 then
leaves six times the updated data, including the first clock tick.
-/

namespace Planar.Drum
open Mortality Sieve OneCounter

variable {s t c b z u v y x a : Nat}

theorem multiply (y : Nat) (lead : Entry (6*u)) :
    Step ⟨0,u,y⟩ ⟨0,6*u,6*y⟩ := by
  refine ⟨⟨.six,rfl,?_,(one_mul _).symm⟩,entry lead _⟩
  change 6*u+0 ≡ 1*(6*u) [MOD width]
  rw [one_mul,add_zero]

private theorem scale (label : 6*u ≡ card s [MOD 5^22]) (y : Nat)
    (c : Nat) (gain : c=6 ∨ c=36) :
    Travel ⟨0,u,y⟩ ⟨0,c*u,c*y⟩ := by
  have mark : 6*(6*u) ≡ 6*card s [MOD 5^22] := label.mul_left 6
  have step := multiply y (gain_low (by unfold Gain; omega) mark)
  rcases gain with rfl|rfl
  · exact Reaches.single step
  · have twice : 6*(6*(6*u)) ≡ 36*card s [MOD 5^22] := by
      rw [show 36*card s=6*(6*card s) by ring]
      exact mark.mul_left _
    rw [show 36*u=6*(6*u) by ring,show 36*y=6*(6*y) by ring]
    exact .tail (Reaches.single step) (multiply _ (gain_low (by unfold Gain; omega) twice))

private theorem headerStep (r : Rule s t c b z) (label : 6*u ≡ card s [MOD 5^22])
    (bill : (2+b)*(6*x)=c*y) :
    ∃ a, Header s c b a ∧ Travel ⟨0,u,y⟩ ⟨beat 0,a,6*(5*x)⟩ := by
  have init := scale label y c r.bounds.1
  have mark : 6*(c*u) ≡ c*card s [MOD 5^22] := by
    rw [Nat.mul_left_comm]
    exact label.mul_left _
  have openAt : Free (beat 0) := (interiors (by decide : 0≤17)).2.2.2.2.1 (by decide)
  have pay : 5*(c*y)=(2+b)*(6*(5*x)) := by rw [← bill]; ring
  have bit := r.bit
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
  · obtain ⟨w,ink⟩ := second (5*(c*u))
    refine ⟨w,header_cut mark (b := 0) ink,.tail init ⟨⟨.two,by exact (by decide : go .two 0=beat 0),ink,pay⟩,openAt.live _ _⟩⟩
  · obtain ⟨w,ink⟩ := third (5*(c*u)+3)
    exact ⟨w,header_cut mark (b := 1) ink,.tail init ⟨⟨.three,by exact (by decide : go .three 0=beat 0),ink,pay⟩,openAt.live _ _⟩⟩

theorem deliver (hs : s≤1023) (ht : t≤1023) (r : Rule s t c b z)
    (label : 6*u ≡ card s [MOD 5^22]) (bill : (2+b)*(6*x)=c*y)
    (test : Check (6*(5^35*x)) z) :
    ∃ a v, Header s c b a ∧ 6*v ≡ 25*(25^17*a+message t z)+6 [MOD width] ∧
      Travel ⟨0,u,y⟩ ⟨0,v,5^37*x⟩ := by
  obtain ⟨a,head,initial⟩ := headerStep r label bill
  let w := 25^17*a+message t z
  have tick : 25^17*(5*x)=5^35*x := by ring
  have good : Live (beat 17) w (6*(25^17*(5*x))) := by
    rw [tick]
    refine ⟨z,⟨(places (le_refl 17)).1,fun h => ((by decide : beat 17≠0) h).elim,
      fun _ => ⟨s,t,c,b,a,hs,ht,r,head,.rfl⟩,fun h => (h rfl).elim⟩,test⟩
  have path := (Script.dispatch t z).route (u := a) (x := 5*x) le_rfl (fun _ => good)
  obtain ⟨v,code,lastPart⟩ := sealLabel w (25^17*(5*x)) a t z rfl
  rw [show 25*(25^17*(5*x))=5^37*x by ring] at lastPart
  exact ⟨a,v,head,code,(initial.trans path).trans lastPart⟩

/-- A label with the register after the last factor of six was withheld. -/
def Labeled (s u : Nat) := 6*u ≡ card s [MOD 5^22]

theorem dispatch (hs : s≤1023) (ht : t≤1023) (r : Rule s t c b z)
    (label : Labeled s u) (bill : (2+b)*(6*x)=c*y)
    (test : Check (6*(5^35*x)) z) :
    ∃ v, Labeled t v ∧ Travel ⟨0,u,y⟩ ⟨0,v,5^37*x⟩ := by
  obtain ⟨a,w,_,code,path⟩ := deliver hs ht r label bill test
  exact ⟨w,(code.of_dvd (by decide)).trans (written_label _ _ _),path⟩

theorem finish (label : Labeled 278 u) (y : Nat) :
    ∃ v w, v ≡ stop [MOD width] ∧ Travel ⟨0,u,y⟩ ⟨0,v,w⟩ := by
  obtain ⟨a,v,head,code,path⟩ := deliver (by decide : 278≤1023) (by decide)
    (Rule.finish rfl) label (x := 2*y) (y := y) (by ring) (.inl rfl)
  have short : a ≡ 10*card 278+1 [MOD 5^23] := by
    refine Nat.ModEq.cancel_left_of_coprime (c := 18) (by decide) ?_
    unfold Header at head
    rw [show 18*a=(2+1)*(6*a) by ring,
      show 18*(10*card 278+1)=5*(36*card 278)+(2+1)*(6*1) by ring]
    exact head
  have full : 25^18*a ≡ 25^18*(10*card 278+1) [MOD width] := short.mul_left' (25^18)
  have close (w : Nat) :
      25^18*w+25*message 790 0+6=25*(25^17*w+message 790 0)+6 := by ring
  have out := (full.add_right (25*message 790 0)).add_right 6
  rw [close,close] at out
  exact ⟨v,_,Nat.ModEq.cancel_left_of_coprime (by decide) ((code.trans out).trans stop_eq),path⟩

end Planar.Drum
