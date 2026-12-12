import Planar.Synchronize

/-!
# Reading a divisibility mask

A marker on a blank kills the word. If every multiple is permitted, the
two periods eventually coincide. Only at such a coincidence can a word
stop or execute a command.
-/

namespace Planar.Sieve.Ribbon
open Mortality Compiler Tape Flow
variable (r : Ribbon) {t : Test} {i z n k : Nat}

/-- At the start of a table cell, previous bits cannot help except
through the signatures tested by the table calendar. -/
def block (t : Test) (v : Vec2) : Flow :=
  ⟨(t.run [] v).succeeds, fun n => ∃ h, Chart.table.Seen 0 h ∧ Hit t n h v⟩

private theorem advanceCell (h : (z==0)=true → r.cell i=.free)
    (win : (block t (r.mix i z n)).within k) :
    ∃ m<k, (block t (r.mix (i+1) (next n z) n)).within m := by
  obtain ⟨l,hist,run⟩ := win
  have data := r.read i z n
  rw [Cell.ordinary _ _ h] at data
  obtain ⟨m,lt,endAt,more⟩ := Test.sweep (Cell.allowed _ _) data hist run
  have len : ((r.cell i).bits (z==0)).length=13 := by rfl
  rw [len] at lt endAt
  exact ⟨m,by omega,_,endAt,more⟩

theorem sound (fit : t.board.strip=r.strip)
    (hit : (block t (r.mix i z n)).within k) : r.Delivered t n k := by
  induction k using Nat.strong_induction_on generalizing i z with
  | h k ih =>
    have normal (h : (z==0)=true → r.cell i=.free) : r.Delivered t n k := by
      obtain ⟨m,lt,move⟩ := r.advanceCell h hit
      exact (ih m lt move).mono lt.le
    by_cases mark : z=0
    · subst z
      cases cell : r.cell i with
      | free => exact normal (fun _ => cell)
      | blank =>
        have data := r.read i 0 n
        rw [cell] at data
        obtain ⟨_,hist,run⟩ := hit
        exact False.elim (Test.readForbidden data hist run)
      | endMark =>
        obtain ⟨_,hist,run⟩ := hit
        obtain ⟨m,le,h,step⟩ := Test.sweep (by decide) (r.gateStep cell) hist run
        exact (r.openGate fit h step).mono (by omega)
    · exact normal (by simp [mark])

private theorem advance (j : Nat) :
    block t (r.mix i (z+j) n) ⤳ block t (r.mix (i+j) z n) := by
  induction j generalizing i with
  | zero => exact Flow.refl _
  | succ j ih =>
    rw [show i+j.succ=i+1+j by omega]
    refine Flow.Routes.thenDo ?_ (ih (i := i+1))
    constructor
    · intro k hit
      obtain ⟨m,lt,h,hist,more⟩ := r.advanceCell (by simp) hit
      exact ⟨h,hist,more.weaken lt.le⟩
    · intro win
      have data := r.read i (z+j+1) n
      rw [Cell.ordinary _ _ (by simp)] at data
      exact Test.rotations data win

theorem legal (hit : (block t (r.mix 0 n n)).within k) : r.cell n≠.blank := by
  have read := (r.advance (t := t) (i := 0) (z := 0) (n := n) n).1 k
  rw [zero_add] at read
  obtain ⟨_,hist,run⟩ := read hit
  intro bad
  have data := r.read n 0 n
  rw [bad] at data
  exact Test.readForbidden data hist run

private theorem turns (safe : ∀ z, n+1 ∣ z+1 → r.cell z≠.blank)
    (win : (t.run [] (r.gate n)).succeeds) (j : Nat)
    (start : n+1 ∣ i) (endAt : r.size ∣ i+(n+1)*(j+1)) :
    (t.run [] (r.mix i n n)).succeeds := by
  have last {p : Nat} (edge : r.size ∣ p+n+1) :
      (t.run [] (r.mix p n n)).succeeds := by
    have scan := r.advance (t := t) (i := p) (z := 0) (n := n) n
    rw [zero_add] at scan
    exact scan.2 (Test.rotations (r.gateStep ((r.delimiter _).mpr edge)) win)
  induction j generalizing i with
  | zero => exact last (by simpa [Nat.add_assoc] using endAt)
  | succ j ih =>
    by_cases edge : r.size ∣ i+n+1
    · exact last edge
    have mark : n+1 ∣ i+n+1 := by rw [Nat.add_assoc]; exact dvd_add start (dvd_refl _)
    have tail := ih mark (by rw [Nat.mul_succ] at endAt; convert endAt using 1; ring)
    have good : r.cell (i+n)=.free := by
      have no := safe _ mark
      have miss := mt (r.delimiter _).mp edge
      cases h : r.cell (i+n) with
      | free => rfl
      | blank => exact False.elim (no h)
      | endMark => exact False.elim (miss h)
    have data := r.read (i+n) 0 n
    rw [good] at data
    have scan := r.advance (t := t) (i := i) (z := 0) (n := n) n
    rw [zero_add] at scan
    rw [Cell.ordinary _ _ (fun _ => rfl)] at data
    exact scan.2 (Test.rotations data tail)

theorem lookup (load : t.board.load=r.load) (strip : t.board.strip=r.strip) :
    (∀ k, (t.pending (sizeOfData n)).within k → r.cell n≠.blank ∧ r.Delivered t n k) ∧
    ((∀ z, n+1 ∣ z+1 → r.cell z≠.blank) → (t.run [] (r.gate n)).succeeds →
      (t.pending (sizeOfData n)).succeeds) := by
  have enter : t.pending (sizeOfData n) ⤳ block t (r.mix 0 n n) := by
    rw [Test.pending,load]
    have move := t.same [] (r.load_act n)
    exact ⟨fun k h => ⟨[],rfl,move.1 k h⟩,move.2⟩
  refine ⟨fun k h => ⟨r.legal (enter.1 k h),r.sound strip (enter.1 k h)⟩,?_⟩
  intro safe win
  refine enter.2 (r.turns safe win (r.size-1) (dvd_zero _) ?_)
  rw [zero_add, Nat.sub_add_cancel r.positive]
  exact dvd_mul_left _ _

end Planar.Sieve.Ribbon
