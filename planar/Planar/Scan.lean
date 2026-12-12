import Planar.Block

/-!
# Scan up to the first pulse

Blanks pass unchanged, except at phase four on Q where a split
may end the scan. After the first ordinary digit of a payload, the
second must be read ordinarily as well.
-/

namespace Planar.Sieve
open Mortality Compiler Tape

variable {q : Chart} {A B d : Int} {h : List Bool} {n k : Nat} {t : Test}

/-- A scan starting at a block boundary. -/
def Along (t : Test) (n : Nat) (q : Chart) (A B : Int) :=
  ∃ h, Flag.Ready h ∧ Hit t n h (signal q A B)

theorem Along.reset (run : Hit t n [] (signal q A B)) : Along t n q A B :=
  ⟨[],.inl rfl,run⟩

theorem second_bit {a : Bool} (unit : ¬P ∣ B) (diff : Z ∣ A-d*B) (small : |d|<100)
    (last : q.flag.bits <:+ h) (first : mark q.bit+d=mark a)
    (run : Hit t n (h++[a]) ((Pipe.cut (dye a)).act (crest q A B))) :
    (∃ b, mark q.tail+d=mark b) ∧ Along t n (q.advance 1) (A-d*B) B := by
  obtain ⟨b,eq,next⟩ := run.alone (crest_tail unit diff small first) (Flag.next last a).safe
  exact ⟨⟨b,eq⟩,_,Flag.both last a b,next.transfer (crest_pass first eq rfl)⟩

private theorem blank (run : Along t n q (Z*A) B) (unit : ¬P ∣ B) (low : Z ∣ A) :
    Along t n (q.advance 1) A B ∨
    (q=⟨true,3⟩ ∧ Firing t n .split (crest q A B)) := by
  obtain ⟨h,clear,win⟩ := run
  have here := win.sweep clear.quietBits (header q A unit)
  have code := List.suffix_append h q.flag.bits
  have diff : Z ∣ A-0*B := by simpa using low
  have turn := here.reading code (crest_head q unit diff (by decide))
  obtain ⟨no,fork,arm,bend,veer,exit⟩ := q.locks
  generalize hf : q.flag=f at turn
  cases turn with
  | bit a eq next =>
    subst f
    have go := (second_bit unit diff (by decide) code eq next).2
    exact .inl (by simpa using go)
  | split _ go => exact .inr ⟨fork hf,go⟩
  | endMark => contradiction
  | arm e _ => obtain rfl := arm hf; contradiction
  | bend e _ => obtain rfl := bend hf; contradiction
  | veer e _ => obtain rfl := veer hf; contradiction
  | exit e _ => obtain rfl := exit hf; contradiction

/-- Either the next pulse is reached or a split interrupts the scan. -/
def Arrive (t : Test) (n : Nat) (q : Chart) (u B : Int) (k : Nat) :=
  (∃ l, (q.advance (k-1)).flag.bits <:+ l ∧ Hit t n l (crest (q.advance (k-1)) u B)) ∨
  ∃ f, f<k ∧ 0<f ∧ q.advance (k-f-1)=⟨true,3⟩ ∧
    Firing t n .split (crest ⟨true,3⟩ (Z^f*u) B)

theorem scan (hit : Along t n q (Z^k*A) B) (pk : 0<k) (unit : ¬P ∣ B) :
    Arrive t n q A B k := by
  induction k, pk using Nat.le_induction generalizing q with
  | base =>
    obtain ⟨h,clear,run⟩ := hit
    unfold Arrive
    rw [Nat.sub_self,Chart.begin]
    rw [pow_one] at run
    exact .inl ⟨_,List.suffix_append h _,run.sweep clear.quietBits (header q A unit)⟩
  | succ k pk ih =>
    rw [pow_succ',mul_assoc] at hit
    rcases blank hit unit (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : k≠0)) _) with more|⟨rfl,stop⟩
    · rcases ih more with ⟨y,tail,endAt⟩|⟨f,lt,pos,slot,go⟩
      · rw [Chart.add,show 1+(k-1)=k by omega] at tail endAt
        exact .inl ⟨_,tail,endAt⟩
      · rw [Chart.add,show 1+(k-f-1)=k+1-f-1 by omega] at slot
        exact .inr ⟨_,by omega,pos,slot,go⟩
    · exact .inr ⟨k,by omega,pk,by rw [show k+1-k-1=0 by omega,Chart.begin],stop⟩

end Planar.Sieve
