import Planar.Stencil

/-! The numerical graph is exactly the graph seen at synchronized command
boundaries. The converse imposes no syntax condition on matrix words. -/

namespace Planar.Sieve.Stencil
open Mortality Compiler Tape OneCounter
variable (s : Stencil) {n m k : Nat}

private theorem follow (closed : s.Closed) (ok : s.legal (sizeOfData n))
    (delivered : s.ribbon.Delivered (s.target m) n k) :
    Reaches s.Step (sizeOfData n) (sizeOfData m) := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    rcases delivered with done | ⟨y,j,op,lt,hit⟩
    · rw [s.ribbon.marker_injective (m := m) done]
      exact .refl _
    · obtain ⟨i,rfl⟩ := grid (op.pos (data_pos n)) (closed ok op)
      have check := s.ribbon.lookup (t := s.target m) (n := i) rfl rfl
      obtain ⟨on,next⟩ := check.1 j hit
      have valid : s.legal (sizeOfData i) := (s.tab_live i).mp on
      exact (Reaches.single (step := s.Step) ⟨op,valid⟩).trans (ih j lt valid next)

private theorem replay {y : Nat} (path : Reaches s.Step (sizeOfData n) y)
    (rest : ∃ i, y=sizeOfData i ∧ ((s.target m).run [] (s.ribbon.gate i)).succeeds) :
    ((s.target m).run [] (s.ribbon.gate n)).succeeds := by
  have valid {x : Nat} (p : Reaches s.Step (sizeOfData n) x) : ∃ i, x=sizeOfData i := by
    induction p with
    | refl => exact ⟨n,rfl⟩
    | tail _ step ih =>
      obtain ⟨i,rfl⟩ := ih
      exact grid (step.1.pos (data_pos i)) (s.spaced _ step.2)
  induction path with
  | refl =>
    obtain ⟨i,same,win⟩ := rest
    obtain rfl : n=i := by unfold sizeOfData at same; omega
    exact win
  | tail path edge ih =>
    obtain ⟨i,rfl⟩ := valid path
    obtain ⟨j,rfl,next⟩ := rest
    have safe (z : Nat) (hz : j+1 ∣ z+1) : s.ribbon.cell z≠.blank :=
      (s.tab_live z).mpr (s.multiples edge.2 (Nat.mul_dvd_mul_left 13 hz))
    have pending := (s.ribbon.lookup (t := s.target m) (n := j) rfl rfl).2 safe next
    obtain ⟨op,issue⟩ := (s.target m).encode (s.ribbon.secure rfl) (data_pos i) (dvd_mul_right 13 _) edge.1 pending
    exact ih ⟨i,rfl,s.ribbon.send rfl op i issue⟩

theorem exact_run (closed : s.Closed) (ok : s.legal (sizeOfData n)) :
    ProjectivelyReachable (s.board.matrices.map IntMatrix2.cast)
      (s.ribbon.gate n) (s.ribbon.gate m) ↔
      Reaches s.Step (sizeOfData n) (sizeOfData m) := by
  refine (Test.unrestricted (t := s.target m) (s.ribbon.align m).drop).trans ?_
  constructor
  · rintro ⟨k,hit⟩
    exact s.follow closed ok (s.ribbon.openGate (h := []) rfl rfl rfl hit)
  · exact fun path => s.replay path ⟨m,rfl,s.ribbon.accept (SameLine.refl _)⟩

end Planar.Sieve.Stencil
