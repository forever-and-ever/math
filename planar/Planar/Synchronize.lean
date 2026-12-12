import Planar.Dispatch

/-! # Stopping or issuing a command at the delimiter -/

namespace Planar.Sieve.Ribbon
open Mortality Compiler Tape
variable (r : Ribbon) {i n k : Nat} {t : Test}

/-- The complete delimiter is next, with no earlier special straddling its start. -/
def Arrived (t : Test) (n k : Nat) :=
  ∃ h, Flag.seal.Ready h ∧ Hit t k h (r.gate n)

theorem command (fit : t.board.strip=r.strip) (op : Command) (n : Nat) :
    SameLine ((Key.fire (.issue op) t.board).act (r.marker n))
      ((Key.command t.board op).act (idle (n+1))) := by
  have act := (r.opened n).read (t.board.strip.chain (Key.command t.board op))
  rw [Pipe.chain_act] at act
  exact act.trans (Pipe.congruent _ (by rw [fit]; exact r.strip_act n))

theorem send (fit : t.board.strip=r.strip) (op : Command) (n : Nat)
    (win : (t.issue op (n+1)).succeeds) : (t.run [] (r.gate n)).succeeds := by
  refine Test.prefix_bits Key.stop _ ?_
  refine (t.same _ (r.align n).drop).2 ?_
  exact Test.prepend (a := .issue op) (List.suffix_append _ _)
    ((t.same [] (r.command fit op n)).2 win)

theorem accept (endAt : SameLine (r.marker n) t.target) : (t.run [] (r.gate n)).succeeds :=
  Test.prefix_bits Key.stop _ ⟨0,.done (List.suffix_append _ _) ((r.align n).drop.trans endAt)⟩

theorem openGate (load : t.board.load=r.load) (fit : t.board.strip=r.strip)
    (safe : r.Shield t.board (n+1)) (grid : 9 ∣ n+1) (arrive : r.Arrived t n k) :
    SameLine (r.marker n) t.target ∨
      ∃ y j, Move t.board (n+1) y ∧ j<k ∧ (t.pending y).within j := by
  obtain ⟨h,hist,hit⟩ := arrive
  have tail := hit.sweep hist.quietBits (r.align n)
  have see : Reads (r.marker n) (-1) :=
    ⟨by rw [mul_neg_one]; exact (r.opened n).head,by decide,by decide⟩
  rcases tail.peel see with stop|⟨a,eq,ready,m,lt,rest⟩
  · exact .inl stop.2.2
  have kind : ∃ op, a=.issue op := by
    have last : Flag.seal.bits <:+ h++Flag.seal.bits := List.suffix_append _ _
    cases a with
    | issue op => exact ⟨op,rfl⟩
    | test => have := Flag.exclusive last (g := .ray) ready; contradiction
    | pair => have := Flag.exclusive last (g := .pair) ready; contradiction
    | _ => contradiction
  obtain ⟨op,rfl⟩ := kind
  have cmd := rest.transfer (r.command fit op n)
  obtain ⟨y,move,cont⟩ := t.decode load safe (by omega) grid op cmd
  exact .inr ⟨y,m,move,lt,cont⟩

end Planar.Sieve.Ribbon
