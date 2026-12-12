import Planar.Stencil

/-! The numerical graph is exactly the graph seen at command boundaries.
No regular-language restriction is imposed on matrix words. -/

namespace Planar.Sieve
open Mortality Compiler Tape OneCounter

theorem Move.pos {b : Board} {n m : Nat} (op : Move b n m) (hn : 0 < n) : 0 < m := by
  cases op with
  | slide _ pos _ | contract _ _ _ pos _ _ => exact pos
  | grow _ => omega

theorem idle_injective {n m : Nat} (hn : 0 < n) (hm : 0 < m)
    (eq : SameLine (idle n) (idle m)) : n=m := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact congrArg Nat.succ (Network.length_injective (((idle_point a).symm.trans eq).trans (idle_point b)))

namespace Stencil
variable (s : Stencil)

/-- No numerical move from a permitted exponent can reach a delimiter. -/
def Closed : Prop := ∀ {n m}, s.legal n → Move s.board n m → 7 ∣ m

/-- A query at the destination of a numerical path. -/
noncomputable def target (m : Nat) (hm : 2 ≤ m) : Test := ⟨s.board, idle m, idle_sees hm⟩

variable {n m k : Nat}

private theorem follow (closed : s.Closed) (ok : s.legal n) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hit : (s.target m hm).reader.Hit k (idle n)) : Reaches s.Step n m := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    rcases (s.target m hm).inspect hn hit with done | ⟨y, j, op, lt, mid⟩
    · obtain rfl := idle_injective (by omega : 0 < n) (by omega : 0 < m) done
      exact .refl _
    · have pos := op.pos (by omega : 0 < n)
      have grid := closed ok op
      obtain ⟨valid, next⟩ := (s.table_read (t := s.target m hm) rfl pos grid).1 j mid
      exact (Reaches.single (step := s.Step) ⟨op, valid⟩).trans (ih j lt valid (by omega) next)

private theorem replay {z : Nat} (hn : 2 ≤ n) (hm : 2 ≤ m) (path : Reaches s.Step n z)
    (rest : ((s.target m hm).run (idle z)).succeeds) :
    ((s.target m hm).run (idle n)).succeeds := by
  have size : ∀ {x}, Reaches s.Step n x → 2 ≤ x := by
    intro x run
    induction run with
    | refl => exact hn
    | tail _ step ih =>
      have grid := s.spaced _ step.2
      have pos := step.1.pos (by omega)
      omega
  induction path with
  | refl => exact rest
  | tail path step ih =>
    have big := size path
    have pos := step.1.pos (by omega)
    exact ih ((s.target m hm).send big step.1
      ((s.table_read (t := s.target m hm) rfl pos (s.spaced _ step.2)).2 ⟨step.2, rest⟩))

theorem exact_run (closed : s.Closed) (ok : s.legal n) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    ProjectivelyReachable (s.board.deck.matrices.map IntMatrix2.cast) (idle n) (idle m) ↔
      Reaches s.Step n m := by
  refine ((s.target m hm).reader.reachable _).trans ?_
  constructor
  · rintro ⟨k, hit⟩
    exact s.follow closed ok hn hm hit
  · exact fun path => s.replay hn hm path (Reader.accept (SameLine.refl _))

end Stencil
end Planar.Sieve
