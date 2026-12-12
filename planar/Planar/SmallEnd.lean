import Planar.SmallBridge

/-! The unfused 121-matrix interpreter. -/

namespace Planar.Small
open Mortality Mortality.OneCounter
open Planar.Store (boundary)
set_option maxRecDepth 12000

theorem nonsingular : ∀ m ∈ matrices, m.Nonsingular := blocks_nonsingular basis Atom.word

theorem reachable (n : Nat) :
    ProjectivelyReachable (matrices.map IntMatrix2.cast) (boundary.frame halt) (boundary.frame (initial n)) ↔
      SourceMachine.QuotientHalts n := by
  refine (blocks_reachable basis Atom.word valid
    (fun a ha => (valid_iff a).2 (List.mem_filter.mp ha).1)
    (fun a ha => ⟨_, in_basis ((valid_iff a).1 ha), representative_word a⟩) _ _).trans ?_
  constructor
  · rintro ⟨xs, ok, act⟩
    exact halts_of_action ok act
  · intro h
    obtain ⟨xs, ok, act⟩ := send_run (Store.encode_run (seeded_complete h))
    exact ⟨xs, ok, act⟩

theorem mortal_iff (n : Nat) : IntegerMortal (boundary.query n :: matrices) ↔ SourceMachine.U2Halts n :=
  boundary.mortal_of_reach nonsingular (reachable n)

theorem no_decider :
    ¬ ∃ accepts : IntMatrix2 → Prop, ComputablePred accepts ∧
      ∀ m, m.RankOne → (accepts m ↔ IntegerMortal (m :: matrices)) :=
  boundary.no_decider mortal_iff

theorem planar_121 :
    ∃ fixed : List IntMatrix2, fixed.length+1=121 ∧ (∀ m ∈ fixed, m.Nonsingular) ∧
      ¬ ∃ accepts : IntMatrix2 → Prop, ComputablePred accepts ∧
        ∀ m, m.RankOne → (accepts m ↔ IntegerMortal (m::fixed)) :=
  ⟨matrices,count,nonsingular,no_decider⟩

end Planar.Small
