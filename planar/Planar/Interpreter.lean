import Planar.Stencil

/-! # Exact interpretation of the arithmetic graph -/

namespace Planar.Sieve.Stencil
open Mortality Compiler Tape OneCounter
variable (s : Stencil) {n m k : Nat}

private theorem follow (closed : s.Closed) (ok : s.legal (n+1))
    (arrive : s.ribbon.Arrived (s.target m) n k) : Reaches s.Step (n+1) (m+1) := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    rcases s.ribbon.openGate rfl rfl (closed ok) (s.spaced _ ok) arrive with
      done|⟨y,j,op,lt,hit⟩
    · rw [s.ribbon.marker_injective (m := m) done]
      exact .refl _
    · have pos := op.pos (by omega)
      obtain ⟨i,rfl⟩ : ∃ i, y=i+1 := ⟨y-1,by omega⟩
      obtain ⟨on,next⟩ := (s.ribbon.lookup (t := s.target m) (n := i) rfl).1 j hit
      have live := (s.tab_live i).mp on
      exact (Reaches.single (step := s.Step) ⟨op,live⟩).trans (ih j lt live next)

private theorem replay {y : Nat} (start : s.legal (n+1)) (path : Reaches s.Step (n+1) y)
    (rest : ∃ i, y=i+1 ∧ Replays (s.target m) (s.ribbon.gate i)) :
    Replays (s.target m) (s.ribbon.gate n) := by
  have valid {x : Nat} (p : Reaches s.Step (n+1) x) : 0<x ∧ s.legal x := by
    induction p with
    | refl => exact ⟨by omega,start⟩
    | tail _ step ih => exact ⟨step.1.pos ih.1,step.2⟩
  induction path with
  | refl =>
    obtain ⟨i,same,win⟩ := rest
    obtain rfl : n=i := by omega
    exact win
  | tail path edge ih =>
    obtain ⟨pos,on⟩ := valid path
    rename_i x z
    obtain ⟨i,rfl⟩ : ∃ i, x=i+1 := ⟨x-1,by omega⟩
    obtain ⟨j,rfl,next⟩ := rest
    have safe (z : Nat) (hz : j+1 ∣ z+1) : s.ribbon.cell z≠.blank :=
      (s.tab_live z).mpr (s.multiples edge.2 hz)
    have pending := (s.ribbon.lookup (t := s.target m) (n := j) rfl).2 safe next
    obtain ⟨op,issue⟩ := (s.target m).encode s.large pos (s.spaced _ on)
      (s.spaced _ edge.2) edge.1 pending
    exact ih ⟨i,rfl,s.ribbon.send rfl op i issue⟩

theorem exact_run (closed : s.Closed) (ok : s.legal (n+1)) :
    ProjectivelyReachable (s.board.matrices.map IntMatrix2.cast)
      (s.ribbon.gate n) (s.ribbon.gate m) ↔ Reaches s.Step (n+1) (m+1) := by
  refine (Test.unrestricted (t := s.target m) (s.ribbon.align m).drop).trans ?_
  constructor
  · rintro ⟨k,hit⟩
    exact s.follow closed ok ⟨[],.inl rfl,hit⟩
  · exact fun path => s.replay ok path ⟨m,rfl,s.ribbon.accept (SameLine.refl _)⟩

end Planar.Sieve.Stencil
