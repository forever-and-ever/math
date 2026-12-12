import Planar.Control

/-!
# Decoding an unfinished instruction

A complete beat multiplies the data by 25 and appends a digit to the
header. At intermediate positions the invariant records the cleared
equations for the unfinished beat, not a putative machine instruction.
-/

namespace Planar.Drum
open Mortality Sieve

/-- Only V adds one to the register. -/
def writeBy : Ratio → Nat
  | .three => 3
  | _ => 0

/-- One inverse arithmetic letter. -/
structure Stroke (r : Ratio) (e u y f v z : Nat) : Prop where
  turn : go r e=f
  ink : r.den*u+writeBy r ≡ r.num*v [MOD width]
  effect : r.den*y=r.num*z

/-- Header plus i complete bits. -/
def Sent (n i u y : Nat) : Prop :=
  ∃ s c b old a m, s≤1023 ∧ Gain c ∧ b≤1 ∧ Sim n s old ∧ Header s c b a ∧
    (2+b)*y=5*25^i*(c*old) ∧ m<25^i ∧ u ≡ 25^i*a+m [MOD width]

/-- The prefix and every possible beat prefix. -/
inductive Past (n : Nat) : Nat → Nat → Nat → Prop
  | head {s y c u} (bound : s≤1023) (gain : Gain c) (run : Sim n s y)
      (cardinal : 6*u ≡ c*card s [MOD 5^22]) : Past n 0 u (c*y)
  | whole {i u y} (hi : i≤17) (prior : Sent n i u y) :
      Past n (beat i) u y
  | firstU {i u y v z} (hi : i≤17) (prior : Sent n i u y) (valid : Live (beat i) u y)
      (code : 5*u ≡ 2*v [MOD width]) (bill : 5*y=2*z) : Past n (afterU i) v z
  | firstV {i u y v z} (hi : i≤17) (prior : Sent n i u y)
      (code : 5*u+3 ≡ 3*v [MOD width]) (bill : 5*y=3*z) : Past n (afterV i) v z
  | left {i u y v z} (hi : i<17) (prior : Sent n i u y)
      (code : 25*u+6 ≡ 6*v [MOD width]) (bill : 25*y=6*z) : Past n (afterUV i) v z
  | right {i u y v} (hi : i≤17) (prior : Sent n i u y)
      (code : 10*u+6 ≡ v [MOD width]) : Past n (afterVH i) v (10*y)

variable {n s t i c y b e f g j u v w z : Nat} {r : Ratio}

theorem Past.start (bound : s≤1023) (run : Sim n s y) (value : 6*u ≡ card s [MOD 5^22]) :
    Past n 0 u y := by
  simpa only [one_mul] using Past.head (c := 1) bound (.inl rfl) run
    (show 6*u ≡ 1*card s [MOD 5^22] by simpa only [one_mul] using value)

theorem Sent.append (h : Sent n i u y) (bit : j≤1)
    (eq : 25*u+(6+9*j) ≡ v [MOD width]) : Sent n (i+1) v (25*y) := by
  obtain ⟨s,c,b,x,a,m,bound,gain,small,run,head,bill,low,code⟩ := h
  refine ⟨s,c,b,x,a,25*m+(6+9*j),bound,gain,small,run,head,?_,?_,?_⟩
  · rw [pow_succ,show (2+b)*(25*y)=25*((2+b)*y) by ring,bill]
    ring
  · rw [pow_succ]; omega
  · rw [pow_succ,show 25^i*25*a+(25*m+(6+9*j))=25*(25^i*a+m)+(6+9*j) by ring]
    exact (Nat.ModEq.symm eq).trans ((code.mul_left _).add_right _)

theorem Sent.result (h : Sent n 17 u y) (live : Live (beat 17) u y) :
    ∃ t x, t≤1023 ∧ y=6*x ∧ Sim n t (25*x) ∧ 25*u+6 ≡ card t [MOD 5^22] := by
  obtain ⟨s,c,b,x,a,m,bound,gain,small,run,head,bill,low,code⟩ := h
  obtain ⟨k,opening,check⟩ := live
  have sent : Packet a m u := code.of_dvd (by decide)
  obtain ⟨q,hq,rule,rfl⟩ :=
    checkPacket bound gain small head low sent (opening.gate rfl)
  obtain ⟨w,effect,sim⟩ := follow run rule bill check
  have out : 25*u+6 ≡ 25*(25^17*a+message q k)+6 [MOD 5^22] :=
    ((code.mul_left 25).add_right 6).of_dvd (by decide)
  exact ⟨q,w,hq,effect,sim,out.trans (written_label _ _ _)⟩

theorem Past.finish (prior : Past n 0 u y) (stopAt : u ≡ stop [MOD 5^22]) :
    SourceMachine.U2Halts n := by
  generalize here : 0=e at prior
  cases prior with
  | @head s x c u bound gain run cardEq =>
    have eq := (cardEq.symm.trans (stopAt.mul_left 6)).trans stop_card
    have low : c*card s ≡ card 790 [MOD 25] := eq.of_dvd (by decide)
    unfold Nat.ModEq at low
    rw [Nat.mul_mod,card_low,card_low] at low
    have unit : c=1 := by unfold Gain at gain; omega
    rw [unit,one_mul] at eq
    have halt := card_inj bound (by decide : 790≤1023) (eq.eq_of_lt_of_lt (card_lt _) (card_lt _))
    exact Sim.halt (halt ▸ run)
  | whole hi _ => exact False.elim ((interiors hi).2.2.2.2.2 here.symm)
  | firstU hi _ _ _ _ => exact False.elim ((interiors hi).1.2.1 here.symm)
  | firstV hi _ _ _ => exact False.elim ((interiors hi).2.1.2.1 here.symm)
  | left hi _ _ _ => exact False.elim (((interiors hi.le).2.2.2.1 hi).2.1 here.symm)
  | right hi _ _ => exact False.elim ((interiors hi).2.2.1.2.1 here.symm)

end Planar.Drum
