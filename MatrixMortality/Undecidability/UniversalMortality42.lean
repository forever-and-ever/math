import MatrixMortality.Pendulum.Integer
import MatrixMortality.Echo.Source
import MatrixMortality.Undecidability.PairAlphabet

/-!
# Mortality of two 4 × 4 integer matrices

The clock and the load are fixed before the program is supplied.
The program determines only two weight functions in the unloading
matrix. All positive words in the physical pair are admissible.
-/

namespace MatrixMortality.Undecidability.SignedQueue
open Echo

/-- The complete primitive-recursive reduction, including both exterior runs. -/
noncomputable def mortality42Reduction :
    PrimrecReduction CodeHalts (MortalityProblem.Mortal (d := 4) (k := 2)) := by
  let b := Echo.source.table
  let tape := fun i => b.initial (Echo.source.word i)
  let m := b.costs.choose
  let y := b.costs.choose_spec.choose
  have parameters := b.costs.choose_spec.choose_spec
  let chart := b.pairChart m y
  let encode := fun q => EffectiveMatrix.integral chart q ∘ changedSeparatorFinEquiv
  refine ⟨fun i => encode (tape i),?_,?_⟩
  · exact (MortalityProblem.primrec encode (fun i row col =>
      EffectiveMatrix.integral_entry_primrec _ (changedSeparatorFinEquiv i) row col)).comp
        Echo.source.effective
  · intro i
    have live : tape i≠[] := List.ne_nil_of_length_pos
      (lt_of_lt_of_le (by have := b.pos; omega) (b.long (Echo.source.word i)))
    have good := Echo.source.valid i
    let v : Beacon.Seed b := ⟨tape i,live,b.initial_size _ good⟩
    obtain ⟨cost,height⟩ := parameters v.bits
    change IsMortal (EffectiveMatrix.integral chart v.bits ∘ changedSeparatorFinEquiv) ↔ _
    rw [isMortal_comp_equiv,EffectiveMatrix.integral_mortal_iff,
      b.chart_value (m := m) (y := y) v cost height,v.pair_iff]
    exact (b.initial_iff _ good).trans (Echo.source.terminates i)

theorem mortality42_not_computable :
    ¬ComputablePred (MortalityProblem.Mortal (d := 4) (k := 2)) :=
  mortality42Reduction.target_not_computable codeHalts_not_computable

end MatrixMortality.Undecidability.SignedQueue
