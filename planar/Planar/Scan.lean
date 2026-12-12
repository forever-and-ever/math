import Planar.Block

/-!
# Scan up to the first pulse

A blank has only one reading, except at phase nine of Q, where
a split may terminate the scan early.
-/

namespace Planar.Sieve
open Mortality Compiler Tape

variable {q : Chart} {A B s : Int} {h : List Bool} {n k : Nat} {t : Test}

/-- A scan starts at a block boundary. On zeros a previous one or
a reset prevents arming at the immediately following pulse. -/
def Along (t : Test) (n : Nat) (q : Chart) (s A B : Int) :=
  ∃ h, q.flag.Ready h ∧ (q=.c → ¬[false] <:+ h) ∧ Hit t n h (signal q s A B)

theorem Along.reset (run : Hit t n [] (signal q s A B)) : Along t n q s A B :=
  ⟨[],.inl rfl,fun _ => by decide,run⟩

theorem Along.after {b : Bool} (last : q.flag.bits <:+ h)
    (one : q=.c → b=true)
    (run : Hit t n (h++[b]) (signal (q.advance 1) s A B)) :
    Along t n (q.advance 1) s A B := by
  refine ⟨_,Flag.Ready.next last (q.same 1).symm,?_,run⟩
  have orig : q.advance 1=.c → q=.c := by cases q <;> simp [Chart.advance]
  intro endAt bad
  have small := List.suffix_of_suffix_length_le bad (List.suffix_append h [b]) (by simp)
  rw [one (orig endAt)] at small
  exact (by decide : ¬[false] <:+ [true]) small

private theorem blank (run : Hit t n h (signal q s (Z*A) B)) (clear : q.flag.Ready h)
    (unit : ¬P ∣ B) (low : P ∣ A) :
    (∃ l, (q.advance 1).flag.Ready l ∧ Hit t n l (signal (q.advance 1) s A B)) ∨
    (q=.q 8 ∧ Firing t n .split (crest q s A B)) := by
  have here := run.sweep clear.quietBits (header q s A unit)
  have code := List.suffix_append h q.flag.bits
  have turn := here.reading code (crest_blank q s unit low)
  have locks : ∀ lane : Chart, (lane.flag=.split → lane=.q 8) ∧
      ((lane.flag=.ray ∨ lane.flag=.zero) → lane.bit=false) := by
    intro lane
    cases lane with
    | r | c => decide
    | q i =>
      have check : ∀ j : Fin 9, ((Chart.q j).flag=.split → Chart.q j=.q 8) ∧
          (((Chart.q j).flag=.ray ∨ (Chart.q j).flag=.zero) → (Chart.q j).bit=false) := by decide
      exact check i
  generalize hf : q.flag=f at turn
  cases turn with
  | bit b eq next =>
    have e : q.bit=b := by cases p : q.bit <;> cases b <;> simp [p] at eq ⊢
    subst b
    subst f
    exact .inl ⟨_,Flag.Ready.next code (q.same 1).symm,next.transfer (crest_same _ _ _ _)⟩
  | fork _ go => exact .inr ⟨(locks q).1 hf,go⟩
  | endMark e | pair e _ | test e _ => split at e <;> contradiction
  | reflect e _ => simp [(locks q).2 (.inl hf)] at e
  | arm e _ _ | triple e _ => simp [(locks q).2 (.inr hf)] at e

/-- A successful run reaches the pulse, or an earlier split. -/
theorem scan (hit : Along t n q s (Z^k*A) B) (pk : 0<k) (unit : ¬P ∣ B) :
    (∃ l, (q.advance (k-1)).flag.bits <:+ l ∧
      (q=.c → k=1 → ¬Key.arm.pre <:+ l) ∧ Hit t n l (crest (q.advance (k-1)) s A B)) ∨
    ∃ f, f<k ∧ 0<f ∧ q.advance (k-f-1)=.q 8 ∧
      Firing t n .split (crest (.q 8) s (Z^f*A) B) := by
  obtain ⟨h,clear,cold,run⟩ := hit
  by_cases short : k=1
  · subst k
    rw [Nat.sub_self,Chart.begin]
    rw [pow_one] at run
    refine .inl ⟨_,List.suffix_append h _,?_,run.sweep clear.quietBits (header q s A unit)⟩
    rintro rfl _ bad
    obtain ⟨l,e⟩ := bad
    have both : (l++[false])++Flag.zero.bits=h++Flag.zero.bits := by
      rw [List.append_assoc]
      exact e
    exact cold rfl ⟨l,List.append_cancel_right both⟩
  have general :
      (∃ l, (q.advance (k-1)).flag.bits <:+ l ∧ Hit t n l (crest (q.advance (k-1)) s A B)) ∨
      ∃ f, f<k ∧ 0<f ∧ q.advance (k-f-1)=.q 8 ∧
        Firing t n .split (crest (.q 8) s (Z^f*A) B) := by
    clear short cold
    induction k, pk using Nat.le_induction generalizing q h with
    | base =>
      rw [Nat.sub_self,Chart.begin]
      rw [pow_one] at run
      exact .inl ⟨_,List.suffix_append h _,run.sweep clear.quietBits (header q s A unit)⟩
    | succ k pk ih =>
      rw [pow_succ',mul_assoc] at run
      rcases blank run clear unit (dvd_mul_of_dvd_left (block_hit pk) _) with
        ⟨l,start,more⟩|⟨rfl,stop⟩
      · rcases ih l start more with ⟨y,tail,endAt⟩|⟨f,lt,pos,slot,go⟩
        · rw [Chart.add,show 1+(k-1)=k by omega] at tail endAt
          exact .inl ⟨_,tail,endAt⟩
        · rw [Chart.add,show 1+(k-f-1)=k+1-f-1 by omega] at slot
          exact .inr ⟨_,by omega,pos,slot,go⟩
      · exact .inr ⟨k,by omega,pk,by rw [show k+1-k-1=0 by omega,Chart.begin],stop⟩
  rcases general with ⟨l,tail,go⟩|stop
  · exact .inl ⟨_,tail,fun _ eq => (short eq).elim,go⟩
  · exact .inr stop

end Planar.Sieve
