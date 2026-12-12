import Planar.Ribbon

/-! Every doubled scan that reaches a command boundary must take the
compound exit at the unique common end of the two periods. -/

namespace Planar.Sieve.Ribbon
open Mortality Compiler Tape Flow

/-- One rotation of the doubled chart. -/
def spin (d : Int) := (Pipe.cut (table+d)).chain (rewind 1 (by decide))

variable (r : Ribbon) {n k i z : Nat}

theorem spin_act (hn : 0 < n) (i z : Nat) :
    SameLine ((spin (r.note 2 i z)).act (r.mix 2 i z n))
      (r.mix 2 (i+1) (next n z) n) := by
  have act := r.rewind_act 2 1 (by decide) (i+1) (next n z) n
  rw [one_mul] at act
  exact Pipe.follow (r.read hn 2 i z) (act.symm ▸ SameLine.refl _)

theorem note_cases (i z : Nat) :
    r.note 2 i z = 0 ∨ r.note 2 i z = 2 ∨ r.note 2 i z = 4 ∨ r.note 2 i z = 6 := by
  rcases r.binary i with h | h <;> cases z <;> norm_num [note, digit, h]

theorem at_four (h : r.note 2 i z = 4) : 0 < z ∧ r.bit i = 2 := by
  cases z <;> simp only [note, digit] at h <;> have := r.binary i <;> omega

theorem at_two (h : r.note 2 i z = 2) : z = 0 := by
  cases z <;> simp only [note, digit] at h <;> have := r.binary i <;> omega

private theorem force {d : Int} (hn : 0 < n) (hd : d = 4 ∨ d = 2)
    (live : LocalAt codingPrime ((Pipe.cut (table+d)).act (r.mix 2 i z n))) :
    r.note 2 i z = d := by
  have hit := (r.sees hn 2 i z).cut.mp live
  have possible := r.note_cases i z
  change (51859:Int) ∣ _ at hit
  omega

private theorem walk {t : Test} {tail : Pipe} (hn : 0 < n)
    (hit : t.reader.Hit k (tail.act ((spin 4).act (r.mix 2 i z n)))) :
    r.note 2 i z = 4 ∧ t.reader.Hit k (tail.act (r.mix 2 (i+1) (next n z) n)) := by
  have nz := (r.sees hn 2 i z).live.1
  have live := tail.back ((spin 4).nz nz) (hit.live (tail.nz ((spin 4).nz nz)))
  rw [spin, Pipe.chain_act] at live
  have eq := r.force hn (.inl rfl) ((rewind 1 (by decide)).back ((Pipe.cut _).nz nz) live)
  have act := r.spin_act hn i z
  rw [eq] at act
  exact ⟨eq, hit.transfer (tail.congruent act)⟩

/-- The three physical factors of the special exit, in application order. -/
def exit := (spin 4).chain ((spin 4).chain ((Pipe.cut (table+2)).chain r.strip))

theorem exit_eq (t : Test) (fit : t.board.unload = r.unload) (v : Vec2) :
    (t.reader.deck.tile .sync).act v = r.exit.act v := by
  change ((Pipe.cut (table+4)).chain t.board.unload).act v = _
  simp only [fit, unload, exit, spin, Pipe.chain_act]

theorem exit_sound {t : Test} (hn : 0 < n) (hit : t.reader.Hit k (r.exit.act (r.mix 2 i z n))) :
    t.reader.Hit k (idle n) := by
  rw [exit, Pipe.chain_act] at hit
  obtain ⟨first, h₁⟩ := r.walk (t := t) hn hit
  obtain ⟨_, b₁⟩ := r.at_four first
  rw [Pipe.chain_act] at h₁
  obtain ⟨second, h₂⟩ := r.walk (t := t) hn h₁
  obtain ⟨_, b₂⟩ := r.at_four second
  rw [Pipe.chain_act] at h₂
  have nz := (r.sees hn 2 (i+2) (next n (next n z))).live.1
  have mid := (Pipe.cut (table+2)).nz nz
  have digitEq := r.force hn (.inr rfl) (r.strip.back mid (h₂.live (r.strip.nz mid)))
  have last := r.at_two digitEq
  have read := r.read hn 2 (i+2) (next n (next n z))
  rw [digitEq, last, next] at read
  rw [last] at h₂
  exact h₂.transfer ((r.strip.congruent read).trans (r.strip_act (r.locate i b₁ b₂) hn))

theorem exit_complete (hn : 0 < n) (time : r.size ∣ i+3) :
    SameLine (r.exit.act (r.mix 2 i 2 n)) (idle n) := by
  obtain ⟨first, second, last⟩ := r.endPair i time
  have x := r.spin_act hn i 2
  have y := r.spin_act hn (i+1) 1
  have z := r.read hn 2 (i+2) 0
  rw [show r.note 2 i 2=4 by norm_num [note, digit, first]] at x
  rw [show r.note 2 (i+1) 1=4 by norm_num [note, digit, second]] at y
  rw [show r.note 2 (i+2) 0=2 by norm_num [note, digit, last]] at z
  exact Pipe.follow x (Pipe.follow y (Pipe.follow z (r.strip_act time hn)))

theorem options (i z : Nat) (t : Test) :
    ∃ a ∈ t.reader.deck.letters, t.reader.deck.tile a = spin (r.note 2 i z) ∧
      ∀ b ∈ t.reader.deck.choices (table+r.note 2 i z), b=a ∨ b=.sync := by
  rcases r.note_cases i z with h | h | h | h
  · rw [h]
    exact ⟨.bit0, by change Key.bit0 ∈ Key.all; decide, rfl,
      by change ∀ b ∈ Key.all.filter (fun x => decide (P ∣ table+0-x.guard)), _; decide⟩
  · rw [h]
    exact ⟨.bit2, by change Key.bit2 ∈ Key.all; decide, rfl,
      by change ∀ b ∈ Key.all.filter (fun x => decide (P ∣ table+2-x.guard)), _; decide⟩
  · rw [h]
    exact ⟨.bit4, by change Key.bit4 ∈ Key.all; decide, rfl,
      by change ∀ b ∈ Key.all.filter (fun x => decide (P ∣ table+4-x.guard)), _; decide⟩
  · rw [h]
    exact ⟨.bit6, by change Key.bit6 ∈ Key.all; decide, rfl,
      by change ∀ b ∈ Key.all.filter (fun x => decide (P ∣ table+6-x.guard)), _; decide⟩

theorem sound {t : Test} (fit : t.board.unload = r.unload) (hn : 0 < n)
    (hit : t.reader.Hit k (r.mix 2 i z n)) : t.reader.Hit k (idle n) := by
  induction k using Nat.strong_induction_on generalizing i z with
  | h k ih =>
    obtain ⟨a, _, act, only⟩ := r.options i z t
    have away : ¬ P ∣ table+r.note 2 i z-t.reader.stop := by
      change ¬(51859:Int) ∣ 10000+r.note 2 i z-6001
      have := r.note_cases i z
      omega
    obtain ⟨b, hb, m, lt, next⟩ := hit.next (r.sees hn 2 i z) away
    have shorter : t.reader.Hit m (idle n) := by
      rcases only b hb with rfl | rfl
      · rw [act] at next
        exact ih m lt (next.transfer (r.spin_act hn i z))
      · rw [r.exit_eq t fit] at next
        exact r.exit_sound (t := t) hn next
    obtain ⟨xs, ok, bound, ends⟩ := shorter
    exact ⟨xs, ok, bound.trans lt.le, ends⟩

end Planar.Sieve.Ribbon
