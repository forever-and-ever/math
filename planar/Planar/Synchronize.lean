import Planar.Ribbon

/-! The command line appears only when both streams have completed a turn. -/

namespace Planar.Sieve.Ribbon
open Mortality Compiler Tape Flow
variable (r : Ribbon) {i z n k : Nat} {t : Test}

/-- Prefix of an aligned command line. -/
def gate (n : Nat) := wrap Key.stop (r.num true 0 n n) (r.den n)

theorem sealed (n : Nat) : Spells (r.gate n) Key.stop (r.mix true 0 n n) :=
  wrapped _ _ (r.unit n)

/-- Executing the shared 120 prefix and stripping the table leaves a pure
unary stream, with its next marker at position 7(n+1). -/
def strip := Pipe.change (-r.base) (r.word 0+Q*r.base) 0 (ink*r.base)
  (by exact fun h => r.safe (by simpa using h))
  (by exact fun h => r.safe ((codingPrime_isPrime.int_dvd_mul h).resolve_left (by decide)))

private theorem place (n : Nat) : P^6*cellBase^n=P^(sizeOfData n-1) := by
  rw [cellBase, ← pow_mul, ← pow_add, show 6+7*n=sizeOfData n-1 by unfold sizeOfData; omega]

theorem strip_act (n : Nat) :
    SameLine (r.strip.act (r.mix true 0 n n)) (idle (sizeOfData n)) := by
  have nz : ink*r.base*r.base ≠ 0 := by
    have u : r.base≠0 := fun h => r.safe (h ▸ dvd_zero _)
    exact mul_ne_zero (mul_ne_zero (by decide) u) u
  rw [strip, mix, Pipe.change_act, idle, ray, wire]
  refine ⟨((ink*r.base*r.base : Int) : Rat)/P, ?_, ?_⟩
  · exact div_ne_zero (by exact_mod_cast nz) (by decide)
  · have ex : P*(P^6*cellBase^n) = P^sizeOfData n := by
      rw [place, ← pow_succ', Nat.sub_add_cancel (by unfold sizeOfData; omega)]
    simp only [num, den, bias, ↓reduceIte, integerVector, Vec2.scale, ← ex]
    push_cast
    have hp : (codingPrime : Rat) ≠ 0 := by decide
    congr 1 <;> field_simp <;> ring

/-- Adjoin the table to an unshifted pure power. -/
def load := (Pipe.port 1 0 1 (-1) (by decide) (by decide)).chain
  (Pipe.change (-ink*r.base) (r.word 0) 0 r.base
    (by exact fun h => r.safe ((codingPrime_isPrime.int_dvd_mul h).resolve_left (by decide))) r.safe)

theorem load_act (n : Nat) :
    SameLine (r.load.act (ray 1 (P^sizeOfData n) 1)) (r.mix false 0 n n) := by
  refine Pipe.follow (Pipe.port_act _ _ _ _) ?_
  rw [wire,Pipe.change_act,mix]
  have ex : P^sizeOfData n = P*(P^6*cellBase^n) := by
    rw [place, ← pow_succ', Nat.sub_add_cancel (by unfold sizeOfData; omega)]
  exact scaled (s := P) (by decide)
    (by unfold num den; rw [ex]; simp only [bias,Bool.false_eq_true,↓reduceIte]; ring)
    (by unfold den; ring)


/-- Delivery is either equality with the endpoint or a legal command
with a strictly shorter continuation at the table entrance. -/
def Delivered (t : Test) (n k : Nat) : Prop :=
  SameLine (r.gate n) t.target ∨
    ∃ m j, Move t.board (sizeOfData n) m ∧ j < k ∧ (t.pending m).within j

theorem Delivered.mono {r : Ribbon} {l : Nat}
    (h : r.Delivered t n k) (le : k ≤ l) : r.Delivered t n l :=
  h.imp_right fun ⟨m,j,move,lt,hit⟩ => ⟨m,j,move,lt.trans_le le,hit⟩

theorem command (fit : t.board.strip=r.strip) (op : Command) (n : Nat) :
    SameLine ((t.reader.deck.tile (.issue op)).act (r.gate n))
      ((Key.command t.board op).act (idle (sizeOfData n))) := by
  have act := (r.sealed n).read (t.board.strip.chain (Key.command t.board op))
  rw [Pipe.chain_act] at act
  exact act.trans (Pipe.congruent _ (by rw [fit]; exact r.strip_act n))

theorem openGate (fit : t.board.strip=r.strip) (hit : t.reader.Hit k (r.gate n)) :
    r.Delivered t n k ∨ ∃ m < k, t.reader.Hit m (r.mix true 0 n n) := by
  have data := r.sealed n
  rcases t.options data.initial hit with stop | ⟨a,ha,m,lt,rest⟩
  · exact .inl (.inl stop.2)
  have cases : a = .one ∨ ∃ op, a = .issue op := by
    change a ∈ [Key.one,.issue (.slide false),.issue (.slide true),.issue .rise,.issue .pick] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr ⟨_,rfl⟩
    · exact .inr ⟨_,rfl⟩
    · exact .inr ⟨_,rfl⟩
    · exact .inr ⟨_,rfl⟩
  rcases cases with rfl | ⟨op,rfl⟩
  · cases data with
    | cons _ step tail =>
      rw [t.rotate (.inr (.inl rfl))] at rest
      have after := t.onlySpin _ _ (by rfl) tail (r.begins true 0 n n)
      exact .inr ⟨m,lt,after.1 m (rest.transfer step)⟩
  · have cn := rest.transfer (r.command fit op n)
    obtain ⟨y,move,cont⟩ := t.decode (by unfold sizeOfData; omega) op cn
    exact .inl (.inr ⟨y,m,move,lt,cont⟩)

theorem gateStep (endAt : r.cell i=.endMark) :
    Spells (r.mix true i 0 n) (Cell.lead true) (r.gate n) := by
  have time := (r.delimiter i).mp endAt
  rw [r.cell_eq,endAt]
  have eq : r.num true (i+1) (next n 0) n = r.num true 0 n n := by
    simp only [num, next,r.reset time]
  rw [eq,show Cell.endMark.digits true (0==0) = Cell.lead true ++ Key.stop by rfl,
    wrap_append]
  exact wrapped _ _ (r.unit n)

end Planar.Sieve.Ribbon
