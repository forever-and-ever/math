import Planar.History

/-!
# Permitted prefixes

For soundness it suffices to remember which bits could have been written
at each position. For completeness we remember the length of the last
uninterrupted stretch of background. No history is part of the matrix
state.
-/

namespace Planar.Sieve
open Mortality Compiler Tape Flow

/-- The position immediately before i. -/
def prev (i : Phase) := ahead i 12

theorem prev_next (i : Phase) : prev (ahead i 1)=i := by
  ext; simp only [prev,ahead]; omega

namespace Chart

/-- Positions where a marker may have changed an ordinary bit. -/
def mutableBit (q : Chart) (i : Phase) : Bool :=
  match q with
  | .guess => [2,5,8,11].contains i.val
  | .confirm => i.val==0
  | .pair | .fork => i.val<2
  | .split => false
  | .table => i.val==6 || i.val==12

/-- Permitted values of the bit at i. -/
def allows (q : Chart) (i : Phase) (b : Bool) := q.mutableBit i || (q.bit i == b)

/-- Check a history in reverse order, stopping before index i. -/
def fits (q : Chart) (exactBits : Bool) : Phase → List Bool → Bool
  | _,[] => true
  | i,b::h => (if exactBits then q.bit (prev i)==b else q.allows (prev i) b) &&
      q.fits exactBits (prev i) h

/-- History consistent with this chart. -/
def Seen (q : Chart) (i : Phase) (h : List Bool) := q.fits false i h.reverse=true

/-- The last k bits are ordinary background bits. -/
def Clean (q : Chart) (i : Phase) (k : Nat) (h : List Bool) :=
  ∀ l : List Bool, l.length ≤ k → q.fits true i l.reverse=true → l <:+ h

variable {q : Chart} {i : Phase} {k : Nat} {h : List Bool} {b : Bool}

theorem Seen.push (a : q.Seen i h) (d : q.allows i b=true) :
    q.Seen (ahead i 1) (h++[b]) := by
  simp only [Seen,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.cons_append,fits,prev_next,Bool.false_eq_true,if_false,d,Bool.true_and]
  exact a

private theorem shrink {l s : List Bool} (h : q.fits false i (l++s)=true) :
    q.fits false i l=true := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    rw [List.cons_append, fits, Bool.and_eq_true] at h
    rw [fits,Bool.and_eq_true]
    exact ⟨h.1,ih h.2⟩

theorem Seen.suffix (a : q.Seen i h) {l : List Bool} (p : l <:+ h) :
    q.fits false i l.reverse=true := by
  obtain ⟨s,rfl⟩ := p
  unfold Seen at a
  rw [List.reverse_append] at a
  exact shrink a

theorem clean_zero (q : Chart) (i : Phase) (h : List Bool) : q.Clean i 0 h := by
  intro l bound _
  rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero bound)]
  exact List.nil_suffix

theorem Clean.push (a : q.Clean i k h) :
    q.Clean (ahead i 1) (k+1) (h++[q.bit i]) := by
  intro l
  induction l using List.reverseRecOn with
  | nil => exact fun _ _ => List.nil_suffix
  | append_singleton l b _ =>
    simp only [List.length_append,List.length_cons,List.length_nil,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,fits,prev_next,
      if_true,Bool.and_eq_true,beq_iff_eq]
    intro le cond
    obtain ⟨eq,ok⟩ := cond
    obtain ⟨s,rfl⟩ := a l (by omega) ok
    exact ⟨s,by rw [List.append_assoc,eq]⟩

/-- Available special and ordinary letters for an observed residue. -/
def options (q : Chart) (i : Phase) (d : Int) :=
  Key.all.filter fun a => a.digit==d && q.fits false i a.pre.reverse

/-- The history and the next digit cannot certify the target. -/
def sealedOff (q : Chart) (i : Phase) (d : Int) :=
  d != -1 || !(q.fits false i Key.stop.reverse)

/-- All legal letters, excluding termination. -/
def Only (q : Chart) (i : Phase) (d : Int) (as : List Key) : Prop :=
  q.sealedOff i d=true ∧ q.options i d=as

instance (q : Chart) (i : Phase) (d : Int) (as : List Key) : Decidable (q.Only i d as) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A sufficient guard for a legal letter after seven or more blanks. -/
def Can (q : Chart) (i : Phase) (a : Key) : Prop :=
  a.pre.length≤7 ∧ q.fits true i a.pre.reverse=true

instance (q : Chart) (i : Phase) (a : Key) : Decidable (q.Can i a) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem Clean.has {l : List Bool} {a : Key} (h : q.Clean i k l) (room : 7≤k) (ok : q.Can i a) :
    a.pre <:+ l := h _ (ok.1.trans room) ok.2

end Chart

variable {t : Test} {q : Chart} {i : Phase} {k n : Nat} {v w : Vec2} {d : Int}

/-- At a marked digit we can use the chart to restrict the first letter. -/
theorem Hit.options {h : List Bool} (run : Hit t n h v) (history : q.Seen i h)
    (see : Reads v d) {as : List Key} (ok : q.Only i d as) :
    ∃ a ∈ as, ∃ m<n, Hit t m (a.record h) ((a.fire t.board).act v) := by
  rcases run.peel see with ⟨rfl,p,_⟩ | ⟨a,rfl,p,next⟩
  · have blocked := ok.1
    simp [Chart.sealedOff,history.suffix p] at blocked
  · refine ⟨a,?_,next⟩
    rw [← ok.2,Chart.options,List.mem_filter]
    exact ⟨a.mem,by simp [history.suffix p]⟩

namespace Test

/-- The two directions use different amounts of information about the history. -/
def lane (t : Test) (q : Chart) (i : Phase) (k : Nat) (v : Vec2) : Flow :=
  ⟨∀ h, q.Clean i k h → (t.run h v).succeeds,
    fun n => ∃ h, q.Seen i h ∧ Hit t n h v⟩

theorem enter (t : Test) (q : Chart) (i : Phase) (v : Vec2) :
    t.run [] v ⤳ t.lane q i 0 v :=
  ⟨fun _ h => ⟨[],rfl,h⟩,fun f => f [] (Chart.clean_zero _ _ _)⟩

theorem lane_same (t : Test) (q : Chart) (i : Phase) (k : Nat) (eq : SameLine v w) :
    t.lane q i k v ⤳ t.lane q i k w :=
  ⟨fun _ ⟨h,a,p⟩ => ⟨h,a,p.transfer eq⟩,fun f h ok => (t.same h eq).2 (f h ok)⟩

theorem blocked (t : Test) (k : Nat) (see : Reads v d) (none : q.Only i d []) :
    t.lane q i k v ⤳ dead := by
  refine ⟨fun n ⟨_,a,h⟩ => ?_,False.elim⟩
  obtain ⟨_,bad,_⟩ := h.options a see none
  exact False.elim (List.not_mem_nil bad)

theorem fire {a : Key} {b : Flow} (see : Reads v d)
    (one : q.Only i d [a]) (ok : q.Can i a) (reset : ∀ h, a.record h=[])
    (act : SameLine ((a.fire t.board).act v) w) (go : t.run [] w ⤳ b)
    (room : b.succeeds → 7≤k) : t.lane q i k v ⤳ b := by
  constructor
  · rintro n ⟨h,hist,hit⟩
    obtain ⟨x,mem,m,lt,tail⟩ := hit.options hist see one
    obtain rfl : x=a := List.mem_singleton.mp mem
    rw [reset] at tail
    exact go.1 n ((tail.transfer act).weaken lt.le)
  · intro win h clean
    refine prepend (clean.has (room win) ok) ?_
    rw [reset]
    exact (t.same [] act).2 (go.2 win)

end Test
end Planar.Sieve
