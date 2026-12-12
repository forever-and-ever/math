import Planar.Engrave

/-!
# Compiling a source instruction

The first beat chooses a counter update and records it together with
the old label. Writing the last bit exposes the next label in the low
fourteen positions.
-/

namespace Planar.Drum
open Mortality Sieve OneCounter

variable {s t b c u v y z g : Nat}

private theorem scale (atStart : u ≡ card s [MOD 5^14]) (gain : Gain c) (y : Nat) :
    Live 0 (c*u) y := by
  have one : u%125=1 := Eq.trans (atStart.of_dvd (by decide : 125 ∣ 5^14)) (card_low s)
  refine entry ?_ _
  rw [Nat.mul_mod,one]
  rcases gain with rfl|rfl|rfl|rfl|rfl <;> unfold Gain <;> decide

private theorem launch (r : Rule s t c b z) (atStart : u ≡ card s [MOD 5^14]) (y : Nat) :
    Travel ⟨0,u,y⟩ ⟨0,c*u,c*y⟩ := by
  have grow2 (x w : Nat) (dest : Live 0 (2*x) (2*w)) :
      Step ⟨0,x,w⟩ ⟨0,2*x,2*w⟩ := by
    refine ⟨⟨.half,rfl,?_,(one_mul _).symm⟩,dest⟩
    change 2*x+0 ≡ 1*(2*x) [MOD width]
    rw [one_mul,add_zero]
  have grow3 (x w : Nat) (dest : Live 0 (3*x) (3*w)) :
      Step ⟨0,x,w⟩ ⟨0,3*x,3*w⟩ := by
    refine ⟨⟨.third,rfl,?_,(one_mul _).symm⟩,dest⟩
    change 3*x+0 ≡ 1*(3*x) [MOD width]
    rw [one_mul,add_zero]
  have dest := scale atStart r.gain (c*y)
  rcases r.bounds.1 with rfl | rfl | rfl | rfl
  · rw [one_mul,one_mul]
    exact .refl _
  · exact Reaches.single (grow2 _ _ dest)
  · rw [show 4*u=2*(2*u) by ring,show 4*y=2*(2*y) by ring] at dest ⊢
    exact .tail (Reaches.single (grow2 _ _ (scale atStart (.inr (.inl rfl)) _))) (grow2 _ _ dest)
  · rw [show 9*u=3*(3*u) by ring,show 9*y=3*(3*y) by ring] at dest ⊢
    have live := scale atStart (c := 3) (.inr (.inr (.inl rfl))) (3*y)
    exact .tail (Reaches.single (grow3 _ _ live)) (grow3 _ _ dest)

private theorem first_ok (r : Rule s t c b z) (h : Header s c b v) (y : Nat) :
    Live (beat 1) v y := by
  have low : (2+b)*v ≡ 5*c+(2+b)*b [MOD 25] := by
    refine (Nat.ModEq.of_dvd (by decide : 25 ∣ 5^15) h).trans ?_
    have one : card s ≡ 1 [MOD 25] := Nat.ModEq.of_dvd (by decide : 25 ∣ 125) (card_low s)
    simpa only [mul_one] using ((one.mul_left c).mul_left 5).add_right ((2+b)*b)
  refine ⟨0,⟨(beat_mem (i := 1) (by decide)).1,
    fun eq => ((by decide : beat 1≠0) eq).elim,fun _ => ?_,
    fun eq => ((by decide : beat 1≠beat 2) eq).elim,
    fun eq => ((by decide : beat 1≠beat 18) eq).elim,fun _ => rfl⟩,.inl rfl⟩
  unfold First
  unfold Nat.ModEq at low
  cases r <;> omega

private theorem headerStep (r : Rule s t c b z) (atStart : u ≡ card s [MOD 5^14])
    (bill : (2+b)*g=5^18*(c*y)) :
    ∃ v w, Header s c b v ∧ g=5^17*w ∧ Travel ⟨0,u,y⟩ ⟨beat 1,v,w⟩ := by
  have co : Nat.Coprime (2+b) width := by
    rcases (show b=0 ∨ b=1 by have := r.bit; omega) with rfl | rfl <;> decide
  obtain ⟨k,_,inv⟩ := Nat.exists_mul_mod_eq_one_of_coprime co (by decide)
  let v := k*(5*(c*u)+(2+b)*b)
  have ink : 5*(c*u)+(2+b)*b ≡ (2+b)*v [MOD width] := by
    have unit : (2+b)*k ≡ 1 [MOD width] := inv.trans (Nat.mod_eq_of_lt (by decide : 1<width)).symm
    rw [show (2+b)*v=(2+b)*k*(5*(c*u)+(2+b)*b) by simp only [v,mul_assoc]]
    simpa only [one_mul] using unit.symm.mul_right (5*(c*u)+(2+b)*b)
  have lead : 5*(c*u) ≡ 5*(c*card s) [MOD 5^15] := (atStart.mul_left c).mul_left' 5
  have head : Header s c b v :=
    (ink.symm.of_dvd (by decide : 5^15 ∣ width)).trans (lead.add_right _)
  have unit : Nat.Coprime (5^17) (2+b) := co.symm.of_dvd_left (by decide)
  have div : 5^17 ∣ g := unit.dvd_of_dvd_mul_left
    ⟨5*(c*y),bill.trans (by rw [show 5^18=5^17*5 by decide,mul_assoc])⟩
  obtain ⟨w,rfl⟩ := div
  have amount : 5*(c*y)=(2+b)*w := by
    refine Nat.eq_of_mul_eq_mul_left (by decide : 0<5^17) ?_
    rw [Nat.mul_left_comm (5^17) (2+b),bill,← Nat.mul_assoc]
    rfl
  refine ⟨v,w,head,rfl,.tail (launch r atStart y) ⟨?_,first_ok r head w⟩⟩
  rcases (show b=0 ∨ b=1 by have := r.bit; omega) with rfl | rfl
  · exact ⟨.two,(by decide : go .two 0=beat 1),ink,amount⟩
  · exact ⟨.three,(by decide : go .three 0=beat 1),ink,amount⟩

/-- A legal instruction with its desired output register. -/
theorem deliver (hs : s≤278) (ht : t≤278) (r : Rule s t c b z)
    (atStart : u ≡ card s [MOD 5^14]) (bill : (2+b)*g=5^18*(c*y)) (ok : Check g z) :
    ∃ a, Header s c b a ∧
      Travel ⟨0,u,y⟩ ⟨0,5*(5^17*a+message t z)+1,5*g⟩ := by
  obtain ⟨a,w,head,rfl,start⟩ := headerStep r atStart bill
  have atGate : Gate (5^17*a+message t z) z := ⟨s,t,c,b,a,hs,ht,r,head,.rfl⟩
  have live : Live (beat 18) (5^17*a+message t z) (5^17*w) := by
    refine ⟨z,⟨(beat_mem le_rfl).1,?_,?_,?_,fun _ => atGate,fun h => (h rfl).elim⟩,ok⟩
    · exact fun h => ((by decide : beat 18≠0) h).elim
    · exact fun h => ((by decide : beat 18≠beat 1) h).elim
    · exact fun h => ((by decide : beat 18≠beat 2) h).elim
  have small : a%5≤1 := (head.last r.bit).trans_le r.bit
  have written := (Script.dispatch t z).route le_rfl small (y := w) (fun _ => live)
  refine ⟨a,head,(start.trans written).trans ?_⟩
  have low := written_label a t z
  exact putBit (i := 18) (b := 1) (by decide) le_rfl le_rfl (ready t _ low)

/-- The initial data value contains only the input exponent. -/
def first (n : Nat) : Point := ⟨0,card 1,2^n⟩

private theorem reaches {n : Nat} {p : SourceMachine.Configuration}
    (run : SourceMachine.Reaches SourceMachine.u2Step (SourceMachine.initialConfiguration n) p) :
    ∃ k w, w ≡ card p.state [MOD 5^14] ∧ Travel (first n) ⟨0,w,data p k⟩ := by
  induction run with
  | refl =>
    refine ⟨0,card 1,.rfl,?_⟩
    simp only [data,SourceMachine.initialConfiguration,primeClock,pow_zero,mul_one]
    exact .refl _
  | @tail q p prior step ih =>
    obtain ⟨k,w,mem,path⟩ := ih
    have qs := (SourceMachine.u2Run_state_bounds prior le_rfl (by decide : 1≤278)).2
    have ps := (SourceMachine.u2Step_state_bounds step).2
    obtain ⟨c,b,z,g,r,bill,test,value⟩ := program step k
    obtain ⟨a,_,next⟩ := deliver qs ps r mem bill test
    rw [value] at next
    exact ⟨k+19,_,written_label a _ _,path.trans next⟩

theorem compile {n : Nat} (halt : SourceMachine.U2Halts n) :
    ∃ w y, w ≡ stop [MOD width] ∧ Travel (first n) ⟨0,w,y⟩ := by
  obtain ⟨l,r,run⟩ := halt
  obtain ⟨k,u,mem,path⟩ := reaches run
  let x := data (SourceMachine.haltConfiguration l r) k
  have bill : (2+0)*(5^18*x)=5^18*(2*x) := Nat.mul_left_comm _ _ _
  obtain ⟨a,head,finish⟩ :=
    deliver le_rfl le_rfl (Rule.finish rfl) mem bill (.inl rfl)
  have short : a ≡ 5*card 278 [MOD 5^15] := by
    refine Nat.ModEq.cancel_left_of_coprime (c := 2) (by decide) ?_
    rw [Nat.mul_left_comm 2]
    exact head
  refine ⟨_,_,?_,path.trans finish⟩
  have pos : 5^18*a ≡ 5^18*(5*card 278) [MOD width] := short.mul_left' (5^18)
  rw [show 5*(5^17*a+message 278 0)+1=5^18*a+5*message 278 0+1 by ring,
    stop,show 5^19*card 278=5^18*(5*card 278) by ring]
  exact (pos.add_right _).add_right _

end Planar.Drum
