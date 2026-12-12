import Planar.Control

/-!
# Invariants of a partially written instruction

The register stores a header followed by a growing suffix of bits.
An entry carries a simulated configuration, possibly scaled by a
short prefix of twos or threes. Between consecutive beats we remember
the live state that issued the first letter.
-/

namespace Planar.Drum
open Mortality Sieve

/-- Only the map with denominator three in reverse appends a one. -/
def writeBy : Ratio → Nat
  | .three => 3
  | _ => 0

/-- One inverse arithmetic letter. -/
structure Stroke (r : Ratio) (e u y f v z : Nat) : Prop where
  turn : go r e=f
  ink : r.den*u+writeBy r ≡ r.num*v [MOD width]
  effect : r.den*y=r.num*z

/-- After i beats, i−1 bits have been written following the header. -/
def Sent (n i u y : Nat) : Prop :=
  ∃ s c b old a m, s≤278 ∧ Gain c ∧ b≤1 ∧ Sim n s old ∧ Header s c b a ∧
    (2+b)*y=5^i*(c*old) ∧ m<5^(i-1) ∧ u ≡ 5^(i-1)*a+m [MOD width]

/-- The three forms of a reachable state. -/
inductive Past (n : Nat) : Nat → Nat → Nat → Prop
  | head {s y c u} (bound : s≤278) (gain : Gain c) (run : Sim n s y)
      (cardinal : u ≡ c*card s [MOD 5^14]) : Past n 0 u (c*y)
  | whole {i u y} (lo : 1 ≤ i) (hi : i≤18) (prior : Sent n i u y) :
      Past n (beat i) u y
  | half {i b u y v} (lo : 1 ≤ i) (hi : i≤18) (bit : b≤1)
      (prior : Sent n i u y) (valid : Live (beat i) u y)
      (mid : v ≡ (2+b)*u [MOD width]) :
      Past n ((2+b)*beat i) v ((2+b)*y)

variable {n s t i c y b e f g j u v w z : Nat} {r : Ratio}

theorem Past.start (bound : s≤278) (run : Sim n s y) (value : u ≡ card s [MOD 5^14]) :
    Past n 0 u y := by
  simpa only [one_mul] using Past.head (c := 1) bound (.inl rfl) run
    (show u ≡ 1*card s [MOD 5^14] by simpa only [one_mul] using value)

theorem Sent.append (h : Sent n i u y) (lo : 1 ≤ i) (bit : j≤1)
    (eq : v ≡ 5*u+j [MOD width]) : Sent n (i+1) v (5*y) := by
  obtain ⟨s,c,b,x,a,m,bound,gain,small,run,head,bill,low,code⟩ := h
  refine ⟨s,c,b,x,a,5*m+j,bound,gain,small,run,head,?_,?_,?_⟩
  · rw [pow_succ,show (2+b)*(5*y)=5*((2+b)*y) by ring,bill]
    ring
  · rw [Nat.add_sub_cancel,show 5^i=5*5^(i-1) by rw [← pow_succ',Nat.sub_add_cancel lo]]
    omega
  · have after := (code.mul_left 5).add_right j
    rw [Nat.add_sub_cancel,show 5^i=5*5^(i-1) by rw [← pow_succ',Nat.sub_add_cancel lo]]
    rw [show 5*5^(i-1)*a+(5*m+j)=5*(5^(i-1)*a+m)+j by ring]
    exact eq.trans after

theorem Sent.commit (h : Sent n 18 u y) (live : Live (beat 18) u y)
    (bit : j≤1) (eq : v ≡ 5*u+j [MOD width]) (site : Site 0 v z) :
    Past n 0 v (5*y) := by
  have one : j=1 := by
    have small : v%5=(5*u+j)%5 := eq.of_dvd (by decide)
    have lead := site.entry rfl
    unfold Gain at lead
    omega
  subst j
  obtain ⟨s,c,b,x,a,m,bound,gain,small,run,head,bill,low,code⟩ := h
  obtain ⟨k,opening,check⟩ := live
  have sent : Packet a m u := code.of_dvd (by decide)
  obtain ⟨q,hq,rule,rfl⟩ :=
    checkPacket bound gain small head low sent (opening.gate rfl)
  refine Past.start hq (follow run rule bill check) ?_
  have out : v ≡ 5*(5^17*a+message q k)+1 [MOD 5^14] :=
    (eq.trans ((code.mul_left 5).add_right 1)).of_dvd (by decide)
  exact out.trans (written_label _ _ _)

theorem Past.finish (prior : Past n 0 u y) (stopAt : u ≡ stop [MOD 5^14]) :
    SourceMachine.U2Halts n := by
  generalize here : 0=e at prior
  cases prior with
  | @head s x c u bound gain run cardEq =>
    have eq := (cardEq.symm.trans stopAt).trans stop_card
    have low : c*card s ≡ card 278 [MOD 125] := eq.of_dvd (by decide)
    unfold Nat.ModEq at low
    rw [Nat.mul_mod,card_low,card_low] at low
    have unit : c=1 := by unfold Gain at gain; omega
    rw [unit,one_mul] at eq
    have last := card_inj bound le_rfl (eq.eq_of_lt_of_lt (card_lt _) (card_lt _))
    exact Sim.halt (last ▸ run)
  | whole lo hi _ => exact False.elim ((phase_marks lo hi).1 here.symm)
  | half lo hi _ _ _ _ =>
    have := (phase_marks lo hi).1
    simp [this] at here

end Planar.Drum
