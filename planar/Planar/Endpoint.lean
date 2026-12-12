import Planar.Cycles
import Planar.Boundary

/-! The variable input is an actual integer matrix, not an oracle for a
natural-number parameter. Its entries are primitive recursive. -/

namespace Planar
open Mortality Mortality.OneCounter Mortality.Compiler Mortality.PeriodicCode
open FixedAllocation PaperTheorem

private theorem intPolynomial (base n : Nat) :
    integerDigitPolynomial base (unaryDigits n) = (base : Int)^n := by
  have eq := (cast_integerDigitPolynomial base (unaryDigits n)).trans (digitPolynomial_unaryDigits base n)
  exact_mod_cast eq

private theorem separator_primrec : Primrec separator := by
  refine (Boundary.rankOne_primrec (Main.integerEncodedConfiguration halt)
    (boundaryPhase 1) counter_primrec).of_eq fun n => ?_
  simp only [separator, Main.integerEncodedConfiguration, intPolynomial, periodicIntegerDenominator,
    unaryDigits_length, Boundary.column]
  rfl

theorem Book.no_decider (b : Book) :
    ¬ ∃ accepts : IntMatrix2 → Prop, ComputablePred accepts ∧
      ∀ m, m.RankOne → (accepts m ↔ IntegerMortal (m :: b.matrices)) := by
  exact exclude_decider separator_primrec (fun _ => integerRankOneMatrix_rankOne
    (Main.integerEncodedConfiguration_nonzero _) (Main.integerEncodedConfiguration_nonzero _))
    b.mortal_iff

set_option maxRecDepth 100000 in
theorem pruned_count : pruned.matrices.length + 1 = 5421 := by decide

set_option maxRecDepth 100000 in
theorem cycles_count : cycles.matrices.length + 1 = 5285 := by decide

theorem planar_5421 :
    ∃ fixed : List IntMatrix2, fixed.length + 1 = 5421 ∧
      (∀ m ∈ fixed, m.Nonsingular) ∧
      ¬ ∃ accepts : IntMatrix2 → Prop, ComputablePred accepts ∧
        ∀ m, m.RankOne → (accepts m ↔ IntegerMortal (m :: fixed)) :=
  ⟨pruned.matrices, pruned_count, pruned.nonsingular, pruned.no_decider⟩

theorem planar_5285 :
    ∃ fixed : List IntMatrix2, fixed.length + 1 = 5285 ∧
      (∀ m ∈ fixed, m.Nonsingular) ∧
      ¬ ∃ accepts : IntMatrix2 → Prop, ComputablePred accepts ∧
        ∀ m, m.RankOne → (accepts m ↔ IntegerMortal (m :: fixed)) :=
  ⟨cycles.matrices, cycles_count, cycles.nonsingular, cycles.no_decider⟩

end Planar
