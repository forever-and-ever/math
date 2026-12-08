import MatrixMortality.RationalBlockReturn
import MatrixMortality.Undecidability.PairAlphabet
import MatrixMortality.Undecidability.UniversalRationalBlock

/-!
# Mortality of two six-dimensional integer matrices is undecidable

Both the positive data waits and the singular zero wait are emitted by a
fixed rational chart and cleared independently.
-/

namespace MatrixMortality.RationalBlock

private theorem eval_load (w : Weights Fraction) (t : List TagLetter) (i : Fin 6) (j : Fin 3) :
    (w.load i j).value t = (evaluate w t).load i j := by
  fin_cases i <;> fin_cases j <;>
    simp [Weights.load, Weights.preD, Weights.preY, evaluate]

private theorem eval_unload (w : Weights Fraction) (t : List TagLetter) (i : Fin 3) (j : Fin 6) :
    (w.unload i j).value t = (evaluate w t).unload i j := by
  fin_cases i <;> fin_cases j <;>
    simp [Weights.unload, Weights.normalizer, Weights.preD, Weights.preY, evaluate]

theorem evaluate_physical (w : Weights Fraction) (t : List TagLetter) :
    EffectiveMatrix.value w.physical t = (evaluate w t).physical := by
  funext l i j
  cases l with
  | none => simp [EffectiveMatrix.value, Weights.physical, eval_load, eval_unload]
  | some _ => fin_cases i <;> fin_cases j <;>
      simp [EffectiveMatrix.value, Weights.physical, Weights.ambient]

end MatrixMortality.RationalBlock

namespace MatrixMortality.Undecidability.UniversalNeary

open RationalBlock

/-- Primitive-recursive reduction to ordinary integer mortality for a binary six-state pair. -/
noncomputable def mortality62Reduction :
    PrimrecReduction CodeHalts (MortalityProblem.Mortal (d := 6) (k := 2)) :=
  blockReduction changedSeparatorFinEquiv (fun b => (effective b).physical)
    (fun b body large => by
      rw [evaluate_physical, evaluate_effective]
      exact physical_mortal_iff_match _ _ _ large)

theorem mortality62_not_computable : ¬ComputablePred (MortalityProblem.Mortal (d := 6) (k := 2)) :=
  mortality62Reduction.target_not_computable codeHalts_not_computable

end MatrixMortality.Undecidability.UniversalNeary
