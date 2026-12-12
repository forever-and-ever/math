import Planar.Synchronize

/-! Exactly six table instructions suffice, independently of the period. -/

namespace Planar.Sieve.Ribbon
open Mortality Compiler Tape Flow
variable (r : Ribbon) {t : Test} {n i z : Nat}

private theorem rotate_one (hn : 0 < n)
    (win : (t.run (r.mix 2 (i+1) (next n z) n)).succeeds) :
    (t.run (r.mix 2 i z n)).succeeds := by
  obtain ⟨a, ha, eq, _⟩ := r.options i z t
  exact Reader.prepend (r := t.reader) ha (by rw [eq]; exact r.spin_act hn i z) win

private theorem rotate_zeros (hn : 0 < n) (j : Nat)
    (win : (t.run (r.mix 2 (i+j) z n)).succeeds) :
    (t.run (r.mix 2 i (z+j) n)).succeeds := by
  induction j generalizing i with
  | zero => exact win
  | succ j ih =>
    rw [show i+j.succ=i+1+j by omega] at win
    exact r.rotate_one hn (ih win)

private theorem rotate_periods (hn : 0 < n) (k : Nat)
    (win : (t.run (r.mix 2 (i+n*k) (n-1) n)).succeeds) :
    (t.run (r.mix 2 i (n-1) n)).succeeds := by
  induction k generalizing i with
  | zero => simpa using win
  | succ k ih =>
    rw [Nat.mul_succ, show i+(n*k+n)=i+(n-1)+1+n*k by omega] at win
    have marker := r.rotate_one (t := t) (i := i+(n-1)) (z := 0) hn (ih win)
    simpa only [zero_add] using r.rotate_zeros hn (n-1) marker

/-- A full common turn always reaches the distinguishing final pattern. -/
theorem complete (fit : t.board.unload = r.unload) (hn : 3 ≤ n)
    (win : (t.run (idle n)).succeeds) :
    (t.run (r.mix 2 n (n-1) n)).succeeds := by
  have pos : 0 < n := by omega
  have many := r.large
  let j := n+n*(r.size-2)
  have time : r.size ∣ j+(n-3)+3 := by
    refine ⟨n, ?_⟩
    have eq : n*r.size=n*(r.size-2)+2*n := by
      conv => lhs; rhs; rw [show r.size=r.size-2+2 by omega]
      ring
    rw [Nat.mul_comm r.size n, eq]
    unfold j
    omega
  have last : (t.run (r.mix 2 (j+(n-3)) 2 n)).succeeds := by
    refine Reader.prepend (r := t.reader) (a := Key.sync) ?_ ?_ win
    · change Key.sync ∈ Key.all
      decide
    · rw [r.exit_eq t fit]
      exact r.exit_complete pos time
  have zeros := r.rotate_zeros pos (n-3) last
  rw [show 2+(n-3)=n-1 by omega] at zeros
  exact r.rotate_periods pos (r.size-2) zeros

private theorem test_zero (t : Test) (hn : 0 < n) (i z : Nat) :
    t.run (r.mix 1 i (z+1) n) ⤳ t.run (r.mix 1 (i+1) z n) := by
  have step := Pipe.follow (r.read hn 1 i (z+1))
    (g := rewind 1 (by decide)) (SameLine.refl _)
  rw [r.rewind_act, one_mul] at step
  have seen := r.sees hn 1 i (z+1)
  rcases r.binary i with off | on
  · have eq : r.note 1 i (z+1)=0 := by simp [note, digit, off]
    rw [eq] at step seen
    have pin : Only (table+0) [.bit0] := by decide
    exact Reader.single (r := t.reader) (a := Key.bit0) seen pin.1 pin.2.1 step
  · have eq : r.note 1 i (z+1)=2 := by simp [note, digit, on]
    rw [eq] at step seen
    have pin : Only (table+2) [.bit2] := by decide
    exact Reader.single (r := t.reader) (a := Key.bit2) seen pin.1 pin.2.1 step

private theorem inspect (t : Test) (hn : 0 < n) (i z : Nat) :
    t.run (r.mix 1 i z n) ⤳
      check (r.bit (i+z)=2) (t.run (r.mix 2 (i+z+1) (n-1) n)) := by
  induction z generalizing i with
  | zero =>
    have seen := r.sees hn 1 i 0
    rcases r.binary i with off | on
    · rw [failed (by simp [off])]
      have eq : r.note 1 i 0=1 := by simp [note, digit, off]
      rw [eq] at seen
      have pin : Only (table+1) [] := by decide
      exact Reader.wrong seen pin.1 pin.2.1
    · rw [Nat.add_zero, passed on]
      have eq : r.note 1 i 0=3 := by norm_num [note, digit, on]
      have step := Pipe.follow (r.read hn 1 i 0)
        (g := rewind 2 (by decide)) (SameLine.refl _)
      rw [r.rewind_act, mul_one, eq] at step
      rw [eq] at seen
      have pin : Only (table+3) [.agree] := by decide
      exact Reader.single (r := t.reader) (a := Key.agree) seen pin.1 pin.2.1 step
  | succ z ih =>
    rw [show i+z.succ=i+1+z by omega]
    exact (r.test_zero t hn i z).thenDo (ih _)

theorem lookup (t : Test) (load : t.board.load = r.load) (unload : t.board.unload = r.unload)
    (pos : 0 < n) (room : r.bit (n-1)=2 → 3 ≤ n) :
    t.pending n ⤳ check (r.bit (n-1)=2) (t.run (idle n)) := by
  obtain ⟨z, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have enter : t.pending (z+1) ⤳ t.run (r.mix 1 0 z (z+1)) := by
    rw [Test.pending, load]
    exact t.reader.same (r.load_act z)
  have step := r.inspect t pos 0 z
  rw [zero_add] at step
  exact (enter.thenDo step).thenDo
    ⟨fun _ h => ⟨h.1, r.sound (t := t) unload pos h.2⟩,
     fun h => ⟨h.1, r.complete (t := t) unload (room h.1) h.2⟩⟩

end Planar.Sieve.Ribbon
