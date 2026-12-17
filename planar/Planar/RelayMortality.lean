import Planar.RelayEmit

/-!
# Undecidability for two integer 3 × 3 matrices of ranks three and two
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec
open MatrixMortality ReturnHinge RationalMatrixClearing Undecidability

noncomputable section
open Classical

namespace Search

/-- Reduction from the universal evaluator, with a rank promise on every output. -/
theorem reduction :
    ∃ f : Nat.Partrec.Code → MortalityProblem 3 2, Computable f ∧
      ∀ c, Mixed (f c) ∧ (CodeHalts c ↔ (f c).Mortal) := by
  obtain ⟨u,e,spec⟩ :=
    Mortality.SourceMachine.LeanWangMortality.halting_manyOneReducible_mortalityFamily_unconditional
  obtain ⟨f,e',ok⟩ := integer_effective
  refine ⟨f ∘ u,e'.comp e,fun c => ⟨(ok (u c)).1,?_⟩⟩
  exact (spec c).trans
    ((Mortality.Main.mortalityFamily_iff_u2Halts (u c)).trans (ok (u c)).2.symm)

/-- No computable predicate can agree with mortality even just on the promise. -/
theorem mixed_undecidable (P : MortalityProblem 3 2 → Prop)
    (agrees : ∀ A, Mixed A → (P A ↔ A.Mortal)) : ¬ ComputablePred P := by
  obtain ⟨f,e,ok⟩ := reduction
  have hard : CodeHalts ≤₀ P :=
    ⟨f,e,fun c => (ok c).2.trans (agrees _ (ok c).1).symm⟩
  exact fun h => codeHalts_not_computable (ComputablePred.computable_of_manyOneReducible hard h)

theorem mortality_hard : CodeHalts ≤₀ @MortalityProblem.Mortal 3 2 := by
  obtain ⟨f,e,ok⟩ := reduction
  exact ⟨f,e,fun c => (ok c).2⟩

/-- There is no algorithm deciding whether two integer 3 × 3 matrices
have a nonempty zero product. -/
theorem mortality_undecidable : ¬ ComputablePred (@MortalityProblem.Mortal 3 2) :=
  mixed_undecidable _ fun _ _ => Iff.rfl

end Search

end

end Planar.Relay
