import MatrixMortality.RationalBlockEffective
import MatrixMortality.Undecidability.UniversalNearySource

/-!
# Universal integer mortality in dimensions three and four

The full finite integer instance, not merely its individual entries or a
rational scalar formula, is primitive recursive in the source program.
-/

namespace MatrixMortality.Undecidability.UniversalNeary

open RationalBlock

/-- Compose one block chart with the fixed universal source, a finite alphabet
relabeling and independent generatorwise integerization. -/
noncomputable def blockReduction {n k : ℕ} {α : Type*} (labels : Fin k ≃ α)
    (chart : ℕ → α → Square (Fin n) Fraction)
    (correct : ∀ b body, 2 ≤ b → (IsMortal (EffectiveMatrix.value (chart b) body) ↔
      Match (b+1) (body.drop b) body)) :
    PrimrecReduction CodeHalts (MortalityProblem.Mortal (d := n) (k := k)) := by
  let b := source.width - 1
  let instanceOf := fun body => EffectiveMatrix.integral (chart b) body ∘ labels
  have width := source.width_large
  have size : b + 1 = source.width := by dsimp [b]; omega
  refine ⟨fun index => instanceOf (source.body index), ?_, ?_⟩
  · exact (MortalityProblem.primrec instanceOf (fun i row col =>
      EffectiveMatrix.integral_entry_primrec _ (labels i) row col)).comp source.body_primrec
  · intro index
    change IsMortal (EffectiveMatrix.integral (chart b) (source.body index) ∘ labels) ↔ _
    rw [isMortal_comp_equiv, EffectiveMatrix.integral_mortal_iff,
      correct b _ (by omega), size, match_iff_halts source.width _ width
        (source.body_divisible index), tagHaltsFrom_iff_codeHalts]

private def twoLetters : Fin 2 ≃ TagLetter where
  toFun i := if i = 0 then .b else .c
  invFun h := match h with | .b => 0 | .c => 1
  left_inv i := by fin_cases i <;> decide
  right_inv h := by cases h <;> decide

/-- Four 3 × 3 integer generators, including the one rank-one separator. -/
noncomputable def mortality34Reduction :
    PrimrecReduction CodeHalts (MortalityProblem.Mortal (d := 3) (k := 4)) :=
  blockReduction ((finSuccEquiv 3).trans
    (((finSuccEquiv 2).trans twoLetters.optionCongr).optionCongr))
    (fun b => family₃ (effective b)) (fun b body _ => by
      rw [evaluate_family₃, evaluate_effective]
      exact ternary_mortal_iff_match ..)

/-- Three 4 × 4 integer generators, including the one rank-one separator. -/
noncomputable def mortality43Reduction :
    PrimrecReduction CodeHalts (MortalityProblem.Mortal (d := 4) (k := 3)) :=
  blockReduction ((finSuccEquiv 2).trans finTwoEquiv.optionCongr)
    (fun b => family₄ (effective b)) (fun b body _ => by
      rw [evaluate_family₄, evaluate_effective]
      exact binary_mortal_iff_match ..)

theorem mortality34_not_computable : ¬ComputablePred (MortalityProblem.Mortal (d := 3) (k := 4)) :=
  mortality34Reduction.target_not_computable codeHalts_not_computable

theorem mortality43_not_computable : ¬ComputablePred (MortalityProblem.Mortal (d := 4) (k := 3)) :=
  mortality43Reduction.target_not_computable codeHalts_not_computable

end MatrixMortality.Undecidability.UniversalNeary
