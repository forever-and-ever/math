import Planar.SpliceRun
import Planar.SmallBridge

/-! The integer mortality reduction after routine-boundary fusion. -/

namespace Planar.Splice
open Mortality Mortality.OneCounter Small
open Planar.Store (boundary)
set_option maxRecDepth 25000

theorem nonsingular : ∀ m ∈ Splice.matrices, m.Nonsingular := blocks_nonsingular alphabet word

private theorem fusion (xs : List Small.Atom) :
    xs.flatMap word = Small.expand (xs.flatMap parts) := by
  rw [Small.expand, List.flatMap_assoc]
  rfl

theorem reachable (n : Nat) :
    ProjectivelyReachable (Splice.matrices.map IntMatrix2.cast) (boundary.frame halt)
      (boundary.frame (initial n)) ↔ SourceMachine.QuotientHalts n := by
  have sound (a : Small.Atom) (ha : a ∈ alphabet) : Allowed a :=
    ⟨(valid_iff a).2 (List.mem_filter.mp (List.mem_filter.mp ha).1).1, (List.mem_filter.mp ha).2⟩
  refine (blocks_reachable alphabet word Allowed sound realization _ _).trans ?_
  constructor
  · rintro ⟨xs, ok, act⟩
    rw [fusion] at act
    refine halts_of_action (xs := xs.flatMap parts) ?_ act
    intro l hl
    obtain ⟨a, ha, mem⟩ := List.mem_flatMap.mp hl
    exact valid_parts a (ok a ha).1 l mem
  · intro h
    obtain ⟨_, ⟨xs, ok, rfl⟩, act⟩ := route_run (Store.encode_run (seeded_complete h))
    refine ⟨xs, ok, ?_⟩
    rw [fusion]
    exact act

theorem planar_112 :
    ∃ fixed : List IntMatrix2, fixed.length+1=112 ∧ (∀ m ∈ fixed, m.Nonsingular) ∧
      ¬ ∃ accepts : IntMatrix2 → Prop, ComputablePred accepts ∧
        ∀ m, m.RankOne → (accepts m ↔ IntegerMortal (m::fixed)) :=
  ⟨Splice.matrices,Splice.count,Splice.nonsingular,boundary.no_decider fun n =>
    boundary.mortal_of_reach Splice.nonsingular (Splice.reachable n)⟩

end Planar.Splice
