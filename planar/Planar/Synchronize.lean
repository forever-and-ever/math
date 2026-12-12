import Planar.Dispatch
import Planar.Barrier

/-! Opening and closing a command at the common delimiter. -/

namespace Planar.Sieve.Ribbon
open Mortality Compiler Tape Flow
variable (r : Ribbon) {i n k : Nat} {t : Test}

/-- Delivery is either equality with the endpoint or a legal command
with a strictly shorter continuation at the table entrance. -/
def Delivered (t : Test) (n k : Nat) : Prop :=
  SameLine (r.marker n) t.target ∨
    ∃ m j, Move t.board (sizeOfData n) m ∧ j < k ∧ (t.pending m).within j

theorem Delivered.mono {r : Ribbon} {l : Nat}
    (h : r.Delivered t n k) (le : k ≤ l) : r.Delivered t n l :=
  h.imp_right fun ⟨m,j,move,lt,hit⟩ => ⟨m,j,move,lt.trans_le le,hit⟩

theorem command (fit : t.board.strip=r.strip) (op : Command) (n : Nat) :
    SameLine ((Key.fire (.issue op) t.board).act (r.marker n))
      ((Key.command t.board op).act (idle (sizeOfData n))) := by
  have act := (r.opened n).read (t.board.strip.chain (Key.command t.board op))
  rw [Pipe.chain_act] at act
  exact act.trans (Pipe.congruent _ (by rw [fit]; exact r.strip_act n))

theorem send (fit : t.board.strip=r.strip) (op : Command) (n : Nat)
    (win : (t.issue op (sizeOfData n)).succeeds) : (t.run [] (r.gate n)).succeeds := by
  refine Test.prefix_bits Key.stop _ ?_
  refine (t.same _ (r.align n).drop).2 ?_
  exact Test.prepend (a := .issue op) (List.suffix_append _ _)
    ((t.same [] (r.command fit op n)).2 win)

theorem accept (endAt : SameLine (r.marker n) t.target) : (t.run [] (r.gate n)).succeeds :=
  Test.prefix_bits Key.stop _ ⟨0,.done (List.suffix_append _ _) ((r.align n).drop.trans endAt)⟩

theorem openGate (load : t.board.load=r.load) (fit : t.board.strip=r.strip) {h : List Bool}
    (hist : Chart.table.Seen 0 h) (hit : Hit t k h (r.gate n)) : r.Delivered t n k := by
  obtain ⟨x,bound,ok,tail⟩ := Test.sweep (by decide) (r.align n) hist hit
  have see : Reads (r.marker n) (-1) :=
    ⟨by rw [mul_neg_one]; exact (r.opened n).head,by decide,by decide⟩
  rcases tail.peel see with stop | ⟨a,eq,ready,m,lt,rest⟩
  · exact .inl stop.2.2
  have mem : a ∈ Chart.table.options 12 (-1) := by
    rw [Chart.options,List.mem_filter]
    exact ⟨a.mem,by rw [← eq,Bool.and_eq_true]; exact ⟨by decide,ok.suffix ready⟩⟩
  have kind : ∃ op, a=.issue op := by
    change a ∈ [Key.issue .rise,Key.issue .pick] at mem
    rcases List.mem_cons.mp mem with rfl|last
    · exact ⟨_,rfl⟩
    · obtain rfl := List.mem_singleton.mp last
      exact ⟨_,rfl⟩
  obtain ⟨op,rfl⟩ := kind
  have cn := rest.transfer (r.command fit op n)
  obtain ⟨y,move,cont⟩ := t.decode (n := sizeOfData n) (r.secure load) (by unfold sizeOfData; omega) (dvd_mul_right _ _) op cn
  exact .inr ⟨y,m,move,by omega,cont⟩

theorem gateStep (endAt : r.cell i=.endMark) :
    r.mix i 0 n=r.gate n := by
  have time := (r.delimiter i).mp endAt
  rw [r.cell_eq,endAt]
  have eq : r.num (i+1) (next n 0) n = r.num 0 n n := by
    simp only [num, next,r.reset time]
  rw [eq]
  rfl

end Planar.Sieve.Ribbon
