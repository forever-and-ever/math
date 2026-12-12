import Planar.Dispatch
import Planar.Ribbon

/-! The command line appears only when both streams have completed a turn. -/

namespace Planar.Sieve.Ribbon
open Mortality Compiler Tape Flow
variable (r : Ribbon) {i z n k : Nat} {t : Test}

/-- The last digit of an aligned command line. -/
def marker (n : Nat) := wrap [-ink] (r.num 0 n n) (r.den n)

/-- The complete synchronization word. -/
def signature := Key.stop.map dye ++ [-ink]

/-- The line just before the seven-digit command. -/
def gate (n : Nat) := wrap signature (r.num 0 n n) (r.den n)

theorem sealed (n : Nat) : Spells (r.gate n) signature (r.mix 0 n n) :=
  wrapped _ _ (r.unit n)

theorem opened (n : Nat) : Spells (r.marker n) [-ink] (r.mix 0 n n) :=
  wrapped _ _ (r.unit n)

theorem align (n : Nat) : Spells (r.gate n) (Key.stop.map dye) (r.marker n) := by
  rw [gate,signature,wrap_append]
  exact wrapped _ _ (r.unit n)

/-- Removing the pulse and stripping the table leaves the unary stream. -/
def strip := Pipe.change (-r.base) (r.word 0) 0 (ink*r.base)
  (by exact fun h => r.safe (by simpa using h))
  (by exact fun h => r.safe ((codingPrime_isPrime.int_dvd_mul h).resolve_left (by decide)))

private theorem place (n : Nat) : P^12*cellBase^n=P^(sizeOfData n-1) := by
  rw [cellBase, ← pow_mul, ← pow_add, show 12+13*n=sizeOfData n-1 by unfold sizeOfData; omega]

theorem strip_act (n : Nat) :
    SameLine (r.strip.act (r.mix 0 n n)) (idle (sizeOfData n)) := by
  have nz : ink*r.base*r.base ≠ 0 := by
    have u : r.base≠0 := fun h => r.safe (h ▸ dvd_zero _)
    exact mul_ne_zero (mul_ne_zero (by decide) u) u
  rw [strip, mix, Pipe.change_act, idle, ray, wire]
  refine ⟨((ink*r.base*r.base : Int) : Rat)/P, ?_, ?_⟩
  · exact div_ne_zero (by exact_mod_cast nz) (by decide)
  · have ex : P*(P^12*cellBase^n) = P^sizeOfData n := by
      rw [place, ← pow_succ', Nat.sub_add_cancel (by unfold sizeOfData; omega)]
    simp only [num, den, integerVector, Vec2.scale, ← ex]
    push_cast
    have hp : (codingPrime : Rat) ≠ 0 := by decide
    congr 1 <;> field_simp <;> ring

/-- Adjoin the table to an unshifted pure power. -/
def load := (Pipe.port 1 0 1 (-1) (by decide) (by decide)).chain
  (Pipe.change (-ink*r.base) (r.word 0) 0 r.base
    (by exact fun h => r.safe ((codingPrime_isPrime.int_dvd_mul h).resolve_left (by decide))) r.safe)

theorem load_act (n : Nat) :
    SameLine (r.load.act (ray 1 (P^sizeOfData n) 1)) (r.mix 0 n n) := by
  refine Pipe.follow (Pipe.port_act _ _ _ _) ?_
  rw [wire,Pipe.change_act,mix]
  have ex : P^sizeOfData n = P*(P^12*cellBase^n) := by
    rw [place, ← pow_succ', Nat.sub_add_cancel (by unfold sizeOfData; omega)]
  exact scaled (s := P) (by decide)
    (by unfold num; rw [ex]; ring)
    (by unfold den; ring)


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

theorem openGate (fit : t.board.strip=r.strip) {h : List Bool}
    (hist : Chart.table.Seen 6 h) (hit : Hit t k h (r.gate n)) : r.Delivered t n k := by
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
  obtain ⟨y,move,cont⟩ := t.decode (n := sizeOfData n) (by unfold sizeOfData; omega) (dvd_mul_right _ _) op cn
  exact .inr ⟨y,m,move,by omega,cont⟩

theorem gateStep (endAt : r.cell i=.endMark) :
    Spells (r.mix i 0 n) (Cell.lead.map dye) (r.gate n) := by
  have time := (r.delimiter i).mp endAt
  rw [r.cell_eq,endAt]
  have eq : r.num (i+1) (next n 0) n = r.num 0 n n := by
    simp only [num, next,r.reset time]
  rw [eq,show Cell.endMark.digits (0==0) = Cell.lead.map dye ++ signature by rfl,
    wrap_append]
  exact wrapped _ _ (r.unit n)

end Planar.Sieve.Ribbon
