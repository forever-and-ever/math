import Planar.RelayDictionary
import MatrixMortality.Undecidability.MortalityPadding

/-!
# One halting reduction for both regions of the mortality table
-/

namespace Planar.Relay
open MatrixMortality Undecidability Mortality

noncomputable section
open Classical

namespace Search

open Primrec

private theorem read_entry {a : ℕ → IntMatrix2} (h : Primrec a) (i j : Fin 2) :
    Primrec fun n => !![(a n).a, (a n).b; (a n).c, (a n).d] i j := by
  have e := (Primrec.of_equiv_iff PaperTheorem.intMatrixEquiv).mpr h
  fin_cases i <;> fin_cases j
  · exact fst.comp e
  · exact fst.comp (snd.comp e)
  · exact fst.comp (snd.comp (snd.comp e))
  · exact snd.comp (snd.comp (snd.comp e))

/-- Label zero carries the only varying matrix. -/
def four (n : ℕ) : Fin (Shuttle.matrices.length+1) → IntMatrix2 :=
  Fin.cases (Shuttle.query n) Shuttle.matrices.get

theorem four_primrec : Primrec fun n => planar (four n) := by
  apply MortalityProblem.primrec
  intro i j k
  refine read_entry (a := fun n => four n i) ?_ j k
  cases i using Fin.cases with
  | zero => exact Shuttle.effective
  | succ i => exact const (Shuttle.matrices.get i)

theorem four_iff (n : ℕ) :
    (planar (four n)).Mortal ↔ SourceMachine.U2Halts n := by
  rw [planar_iff,List.ofFn_succ]
  have tail : (fun i => four n i.succ) = Shuttle.matrices.get := by
    funext i
    exact Fin.cases_succ _
  rw [tail,List.ofFn_get]
  exact Shuttle.mortal_iff n

theorem planar_hard : CodeHalts ≤₀ @MortalityProblem.Mortal 2 4 :=
  SourceMachine.LeanWangMortality.halting_manyOneReducible_mortalityFamily_unconditional.trans
    ⟨_,four_primrec.to_comp,fun n => (Main.mortalityFamily_iff_u2Halts n).trans (four_iff n).symm⟩

/-- The two minimal corners and every enlargement by zero blocks or duplicate labels. -/
theorem frontier_hard {d k : ℕ} (covered : (2 ≤ d ∧ 4 ≤ k) ∨ (3 ≤ d ∧ 2 ≤ k)) :
    CodeHalts ≤₀ @MortalityProblem.Mortal d k := by
  rcases covered with ⟨hd,hk⟩|⟨hd,hk⟩
  · exact planar_hard.trans (MortalityProblem.enlarge hd hk (by decide)).toManyOne
  · exact mortality_hard.trans (MortalityProblem.enlarge hd hk (by decide)).toManyOne

theorem frontier_undecidable {d k : ℕ} (covered : (2 ≤ d ∧ 4 ≤ k) ∨ (3 ≤ d ∧ 2 ≤ k)) :
    ¬ ComputablePred (@MortalityProblem.Mortal d k) :=
  fun h => codeHalts_not_computable
    (ComputablePred.computable_of_manyOneReducible (frontier_hard covered) h)

end Search

end

end Planar.Relay
