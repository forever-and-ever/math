import Planar.Guard

/-!
# Reading to the first pulse

Every blank can be read with a digit deletion. Only the copies of the
guessing word allow another action, and only at position zero modulo
thirteen. The history bounds suffice in both directions.
-/

namespace Planar.Sieve
open Mortality Compiler Tape Flow

namespace Chart

/-- Signature of a possible guess, including its phase. -/
def slot (q : Chart) (i : Phase) := (q==.guess || q==.confirm || q==.cross) && i==0

theorem slots {q : Chart} {i : Phase} (h : q.slot i=true) :
    (q=.guess ∨ q=.confirm ∨ q=.cross) ∧ i=0 := by simpa [slot,or_assoc] using h

theorem slot_can {q : Chart} {i : Phase} (h : q.slot i=true) : q.Can i .split := by
  obtain ⟨q',rfl⟩ := slots h
  rcases q' with rfl|rfl|rfl <;> decide

/-- Numerical value of a background bit. -/
def val (q : Chart) (i : Phase) : Int := if q.bit i then 1 else 0

theorem turns (q : Chart) (i : Phase) :
    q.atBit i=dye (q.bit i)+P*q.atBit (ahead i 1) := by
  have shift : ∀ j : Phase, q.raw j=(if q.bit j then 1 else 0)*L+P*q.raw (ahead j 1) := by
    cases q <;> decide
  unfold atBit
  rw [shift i]
  unfold dye ink
  cases q.bit i <;> simp only [if_true, Bool.false_eq_true,if_false] <;> ring

theorem blank (q : Chart) (i : Phase) :
    q.Only i (q.val i) (Key.bit (q.bit i) :: if q.slot i then [.split] else []) := by
  have list : ∀ j : Phase, q.Only j (q.val j)
      (Key.bit (q.bit j) :: if q.slot j then [.split] else []) := by
    cases q <;> decide
  exact list i

theorem permits (q : Chart) (i : Phase) : q.allows i (q.bit i)=true := by simp [allows]

end Chart

/-- The line with k blanks before a pulse of (as yet unspecified) numerator D. -/
def signal (q : Chart) (i : Phase) (s D B : Int) (k : Nat) :=
  wire (q.atBit i) s (P^(k+1)*D) B

variable {q : Chart} {i : Phase} {s D B d : Int} {k l : Nat}

theorem signal_digit (q : Chart) (i : Phase) (s D : Int) (k : Nat) (unit : ¬P ∣ B) :
    Reads (signal q i s D B (k+1)) (q.val i) := by
  have low := wire_zero (q.atBit i) s unit (dvd_mul_of_dvd_left (power_hit (Nat.succ_pos k)) D)
  refine ⟨?_,by unfold Chart.val; split <;> decide,by unfold Chart.val; split <;> decide⟩
  rw [signal,pow_succ' P (k+1),mul_assoc]
  refine low.adjust ?_
  rw [Chart.turns]
  simp only [Chart.val,dye]
  cases q.bit i <;> simp

theorem signal_step (q : Chart) (i : Phase) (s D B : Int) (k : Nat) :
    SameLine ((Pipe.cut (dye (q.bit i))).act (signal q i s D B (k+1)))
      (signal q (ahead i 1) s D B k) := by
  rw [signal,wire,Pipe.cut_act,signal,wire,Chart.turns,pow_succ' P (k+1)]
  exact scaled (s := P) (by decide) (by ring) rfl

theorem signal_head (q : Chart) (i : Phase) (unit : ¬P ∣ B)
    (digit : P ∣ s*D-ink*d*B) (lo : -100 ≤ q.val i+d) (hi : q.val i+d≤30000) :
    Reads (signal q i s D B 0) (q.val i+d) := by
  refine ⟨⟨s*D+q.atBit i*B,B,unit,?_,?_⟩,lo,hi⟩
  · have eq : q.atBit i=ink*q.val i+P*q.atBit (ahead i 1) := by
      rw [Chart.turns]
      unfold Chart.val dye
      cases q.bit i <;> simp
    rw [eq,show s*D+(ink*q.val i+P*q.atBit (ahead i 1))*B-ink*(q.val i+d)*B=
      (s*D-ink*d*B)+P*(q.atBit (ahead i 1)*B) by ring]
    exact dvd_add digit (dvd_mul_right _ _)
  · rw [signal,wire,pow_one]
    exact scaled (s := P) (by decide) (by ring) rfl

namespace Test
variable (t : Test)

/-- Result of leaving the scan, r ticks before the pulse. -/
def leave (s D B : Int) (r : Nat) :=
  t.run [] ((Key.action t.board .split).act (ray s (P^r*D) B))

/-- All guesses made before the first pulse. Short guesses are included
in soundness but are not needed for completeness. -/
def bids (q : Chart) (i : Phase) (s D B : Int) (k : Nat) : Flow :=
  ⟨∃ j, j<k ∧ 13≤j ∧ q.slot (ahead i j) ∧ (t.leave s D B (k-j)).succeeds,
   fun n => ∃ j, j<k ∧ q.slot (ahead i j) ∧ (t.leave s D B (k-j)).within n⟩

private theorem split_line (slot : q.slot i) (s D B : Int) (k : Nat) :
    SameLine ((Key.split.fire t.board).act (signal q i s D B (k+1)))
      ((Key.action t.board .split).act (ray s (P^(k+1)*D) B)) := by
  rw [Key.fire,Pipe.chain_act]
  refine Pipe.congruent _ ?_
  rw [signal,pow_succ' P (k+1),mul_assoc]
  obtain ⟨choice,rfl⟩ := Chart.slots slot
  rcases choice with rfl|rfl|rfl <;> exact cut_zero _ _ _ _

private theorem skip (q : Chart) (i : Phase) (s D B : Int) (k l : Nat)
    (win : (t.lane q (ahead i 1) (l+1) (signal q (ahead i 1) s D B k)).succeeds) :
    (t.lane q i l (signal q i s D B (k+1))).succeeds := by
  intro h clean
  exact write (q.bit i) ((t.same _ (signal_step _ _ _ _ _ _)).2 (win _ clean.push))

theorem scan (q : Chart) (i : Phase) (s D : Int) (unit : ¬P ∣ B) (k l : Nat) :
    t.lane q i l (signal q i s D B k) ⤳
      fork (t.lane q (ahead i k) (l+k) (signal q (ahead i k) s D B 0)) (t.bids q i s D B k) := by
  constructor
  · intro n
    induction k generalizing l i with
    | zero => rw [ahead_zero,Nat.add_zero]; exact Or.inl
    | succ k ih =>
      rintro ⟨h,hist,hit⟩
      obtain ⟨a,mem,m,lt,next⟩ := hit.options hist (signal_digit q i s D k unit) (q.blank i)
      rcases List.mem_cons.mp mem with rfl|tail
      · rw [Key.bit_record,Key.bit_act] at next
        have step := (next.transfer (signal_step _ _ _ _ _ _)).weaken lt.le
        have cont := ih (ahead i 1) (l+1) ⟨_,hist.push (q.permits i),step⟩
        rw [ahead_add, Nat.add_assoc, Nat.one_add] at cont
        rcases cont with finish | ⟨j,early,slot,w⟩
        · exact .inl finish
        · refine .inr ⟨j+1,by omega,?_,?_⟩
          · rwa [ahead_add,Nat.one_add] at slot
          · rwa [Nat.succ_sub_succ_eq_sub]
      · have active : q.slot i=true := by
          by_contra no
          simp [no] at tail
        rw [if_pos active] at tail
        obtain rfl : a=.split := List.mem_singleton.mp tail
        refine .inr ⟨0,by omega,by rwa [ahead_zero],?_⟩
        exact (next.transfer (t.split_line active s D B k)).weaken lt.le
  · intro win
    rcases win with stop | ⟨j,early,room,slot,go⟩
    · induction k generalizing i l with
      | zero => rwa [ahead_zero,Nat.add_zero] at stop
      | succ k ih =>
        refine t.skip q i s D B k l (ih (ahead i 1) (l+1) ?_)
        rwa [ahead_add,Nat.add_assoc,Nat.one_add]
    · have enough : 13≤l+j := by omega
      clear room
      induction j generalizing i k l with
      | zero =>
        rw [ahead_zero] at slot
        cases k with
        | zero => omega
        | succ k =>
          intro h clean
          refine prepend (a := .split) (clean.has enough (Chart.slot_can slot)) ?_
          exact (t.same [] (t.split_line slot s D B k)).2 go
      | succ j ih =>
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
        refine t.skip q i s D B k l (ih (ahead i 1) (k := k) (l+1) (by omega) ?_ ?_ (by omega))
        · rwa [ahead_add,Nat.one_add]
        · rwa [Nat.succ_sub_succ_eq_sub] at go

end Test
end Planar.Sieve
