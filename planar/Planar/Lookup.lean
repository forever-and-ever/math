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

theorem sound (fit : t.board.strip=r.strip)
    (hit : t.reader.Hit k (r.mix i z n)) : r.Delivered t n k := by
  induction k using Nat.strong_induction_on generalizing i z with
  | h k ih =>
    have normal (h : (z==0)=true → r.cell i=.free) : r.Delivered t n k := by
      obtain ⟨m,lt,move⟩ := t.shorter _ _ (g := ink) (Cell.ordinary _ _ h)
        (r.read i z n) (r.begins _ _ _) hit
      exact (ih m lt move).mono lt.le
    by_cases mark : z=0
    · subst z
      cases cell : r.cell i with
      | free => exact normal (fun _ => cell)
      | blank =>
        have data := r.read i 0 n
        rw [cell] at data
        exact False.elim ((t.readForbidden data).1 k hit)
      | endMark =>
        obtain ⟨m,lt,advance⟩ := t.shorter _ _ (g := ink) (by rfl)
          (r.gateStep cell) (r.sealed n).initial hit
        exact (r.openGate fit advance).mono lt.le
    · exact normal (by simp [mark])

private theorem advance (j : Nat) :
    t.run (r.mix i (z+j) n) ⤳ t.run (r.mix (i+j) z n) := by
  induction j generalizing i with
  | zero => exact Flow.refl _
  | succ j ih =>
    rw [show i+j.succ=i+1+j by omega]
    have one := t.onlySpin _ _ (Cell.ordinary (r.cell i) false (by simp))
      (r.read i (z+j+1) n) (r.begins _ _ _)
    exact one.thenDo ih

theorem legal (hit : t.reader.Hit k (r.mix 0 n n)) : r.cell n≠.blank := by
  have run := (r.advance (t := t) (i := 0) (z := 0) (n := n) n).1 k
  rw [zero_add] at run
  intro bad
  have data := r.read n 0 n
  rw [bad] at data
  exact (t.readForbidden data).1 k (run hit)

private theorem turns (safe : ∀ z, n+1 ∣ z+1 → r.cell z≠.blank)
    (win : (t.run (r.gate n)).succeeds) (j : Nat)
    (start : n+1 ∣ i) (endAt : r.size ∣ i+(n+1)*(j+1)) :
    (t.run (r.mix i n n)).succeeds := by
  have last {p : Nat} (edge : r.size ∣ p+n+1) :
      (t.run (r.mix p n n)).succeeds := by
    have scan := r.advance (t := t) (i := p) (z := 0) (n := n) n
    rw [zero_add] at scan
    exact scan.2 (t.rotations (by rfl) (r.gateStep ((r.delimiter _).mpr edge)) win)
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
    exact scan.2 (t.rotations (by rfl) data tail)

theorem lookup (load : t.board.load=r.load) (strip : t.board.strip=r.strip) :
    (∀ k, (t.pending (sizeOfData n)).within k → r.cell n≠.blank ∧ r.Delivered t n k) ∧
    ((∀ z, n+1 ∣ z+1 → r.cell z≠.blank) → (t.run (r.gate n)).succeeds →
      (t.pending (sizeOfData n)).succeeds) := by
  have enter : t.pending (sizeOfData n) ⤳ t.run (r.mix 0 n n) := by
    rw [Test.pending,load]
    exact t.reader.same (r.load_act n)
  refine ⟨fun k h => ⟨r.legal (enter.1 k h),r.sound strip (enter.1 k h)⟩,?_⟩
  intro safe win
  refine enter.2 (r.turns safe win (r.size-1) (dvd_zero _) ?_)
  rw [zero_add, Nat.sub_add_cancel r.positive]
  exact dvd_mul_left _ _

end Planar.Sieve.Ribbon
