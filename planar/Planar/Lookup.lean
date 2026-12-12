import Planar.Synchronize

/-!
# A table lookup

A live computation cannot skip an invalid first marker. Even if it skips
an agreement or a joint end, it can only get out through a joint end.
-/

namespace Planar.Sieve.Ribbon
open Mortality Compiler Tape Flow
variable (r : Ribbon) {t : Test} {i z n k : Nat}

private theorem ordinaryStep (post : Bool)
    (h : (z==0) = true → post = true ∧ r.cell i≠.endMark)
    (hit : t.reader.Hit k (r.mix post i z n)) :
    ∃ m < k, t.reader.Hit m (r.mix post (i+1) (next n z) n) := by
  have data := r.read post i z n
  have ok := Cell.ordinary _ _ _ h
  cases post
  · exact t.shorter _ _ (g := ink) ok data (r.begins _ _ _ _) hit
  · exact t.shorter _ _ (g := 2*ink) ok data (r.begins _ _ _ _) hit

theorem sound (fit : t.board.strip=r.strip) {post : Bool}
    (hit : t.reader.Hit k (r.mix post i z n)) : r.Delivered t n k := by
  induction k using Nat.strong_induction_on generalizing i z post with
  | h k ih =>
    have normal (h : (z==0)=true → post=true ∧ r.cell i≠.endMark) : r.Delivered t n k := by
      obtain ⟨m,lt,move⟩ := r.ordinaryStep post h hit
      exact (ih m lt move).mono lt.le
    by_cases mark : z=0
    · subst z
      cases post with
      | false =>
        have data := r.read false i 0 n
        by_cases yes : r.cell i=.free
        · rw [yes] at data
          obtain ⟨m,lt,stay|pass⟩ := t.readAgreement data hit
          · exact (ih m lt stay).mono lt.le
          · exact (ih m lt (pass.transfer (r.activate _ _ _))).mono lt.le
        · exact False.elim ((t.readForbidden yes data).1 k hit)
      | true =>
        by_cases done : r.cell i=.endMark
        · obtain ⟨m,lt,advance⟩ := t.shorter _ _ (g := 2*ink) (by rfl)
            (r.gateStep done) (r.sealed n).initial hit
          rcases r.openGate fit advance with h | ⟨l,le,next⟩
          · exact h.mono lt.le
          · exact (ih l (le.trans lt) next).mono (le.trans lt).le
        · exact normal (fun _ => ⟨rfl,done⟩)
    · exact normal (by simp [mark])

private theorem ordinary (post : Bool) :
    t.run (r.mix post i (z+1) n) ⤳ t.run (r.mix post (i+1) z n) :=
  t.readOrdinary (by simp) (r.read post i (z+1) n) (r.begins _ _ _ _)

private theorem advance (post : Bool) (j : Nat) :
    t.run (r.mix post i (z+j) n) ⤳ t.run (r.mix post (i+j) z n) := by
  induction j generalizing i with
  | zero => exact Flow.refl _
  | succ j ih =>
    rw [show i+j.succ=i+1+j by omega]
    exact (r.ordinary post).thenDo ih

theorem legal {t : Test} (hit : t.reader.Hit k (r.mix false 0 n n)) : r.cell n=.free := by
  have run := (r.advance (t := t) (i := 0) (z := 0) (n := n) false n).1 k
  rw [zero_add] at run
  by_contra bad
  exact (t.readForbidden bad (r.read false n 0 n)).1 k (run hit)

private theorem fullTurns (j : Nat)
    (win : (t.run (r.mix true (i+(n+1)*j) n n)).succeeds) :
    (t.run (r.mix true i n n)).succeeds := by
  induction j generalizing i with
  | zero => simpa using win
  | succ j ih =>
    rw [Nat.mul_succ, show i+((n+1)*j+(n+1))=i+n+1+(n+1)*j by omega] at win
    have data := r.read true (i+n) 0 n
    have steps := t.rotations (by cases r.cell (i+n) <;> rfl) data (ih win)
    have clear := r.advance (t := t) (i := i) (z := 0) (n := n) true n
    rw [zero_add] at clear
    exact clear.2 steps

theorem complete (yes : r.cell n=.free) (win : (t.run (r.gate n)).succeeds) :
    (t.run (r.mix false 0 n n)).succeeds := by
  let j := 2*r.size-2
  let i := n+1+(n+1)*j
  have time : r.size ∣ i+n+1 := by
    have eq : j+2=2*r.size := by unfold j; have := r.positive; omega
    refine ⟨2*(n+1),?_⟩
    calc
      i+n+1 = (n+1)*(j+2) := by unfold i; ring
      _ = _ := by rw [eq]; ring
  have ready := r.gateStep ((r.delimiter _).mpr time) (n := n)
  have land := t.rotations (by rfl) ready win
  have last := r.advance (t := t) (i := i) (z := 0) (n := n) true n
  rw [zero_add] at last
  have post := r.fullTurns (t := t) (i := n+1) j (last.2 land)
  have step := r.read false n 0 n
  rw [yes] at step
  have first : Spells (r.mix false n 0 n) ([ink,0,ink]++[ink,0,0,0]) _ := step
  obtain ⟨_,left,right⟩ := first.cut
  have start := t.rotations (by rfl) left ((t.switch right).2
    (.inr ((t.reader.same (r.activate _ _ _)).2 post)))
  have clear := r.advance (t := t) (i := 0) (z := 0) (n := n) false n
  simp only [zero_add] at clear
  exact clear.2 start

theorem lookup (load : t.board.load=r.load) (strip : t.board.strip=r.strip) :
    (∀ k, (t.pending (sizeOfData n)).within k → r.cell n=.free ∧ r.Delivered t n k) ∧
    (r.cell n=.free → (t.run (r.gate n)).succeeds → (t.pending (sizeOfData n)).succeeds) := by
  have enter : t.pending (sizeOfData n) ⤳ t.run (r.mix false 0 n n) := by
    rw [Test.pending,load]
    exact t.reader.same (r.load_act n)
  exact ⟨fun k h => ⟨r.legal (enter.1 k h),r.sound strip (enter.1 k h)⟩,
    fun yes win => enter.2 (r.complete yes win)⟩

end Planar.Sieve.Ribbon
