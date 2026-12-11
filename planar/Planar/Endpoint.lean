import Planar.Cycles
import Mortality.PaperTheorem

/-! The variable input is an actual integer matrix, not an oracle for a
natural-number parameter. Its entries are primitive recursive. -/

namespace Planar
open Mortality Mortality.OneCounter Mortality.Compiler Mortality.PeriodicCode
open FixedAllocation PaperTheorem
open LeanWang.Kari.SignedPrimrec

private theorem intPolynomial (base n : Nat) :
    integerDigitPolynomial base (unaryDigits n) = (base : Int)^n := by
  have eq := (cast_integerDigitPolynomial base (unaryDigits n)).trans (digitPolynomial_unaryDigits base n)
  exact_mod_cast eq

private theorem counter_primrec : Primrec (fun n => (initial n).counter) := by
  have power : Primrec₂ ((· ^ ·) : Nat → Nat → Nat) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  simpa [initial, encodeSource, SourceMachine.initialConfiguration, primeCode, primeClock] using
    (Primrec.pred.comp (Primrec.nat_mul.comp (power.comp (Primrec.const 2) Primrec.id)
      (Primrec.const 5)))

private theorem separator_primrec : Primrec separator := by
  let x := fun n => (initial n).counter
  let p := codingPrime
  have powNat : Primrec₂ ((· ^ ·) : Nat → Nat → Nat) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have powInt {f : Nat → Nat} (hf : Primrec f) : Primrec (fun n => (p : Int) ^ f n) := by
    simpa using (intOfNat.comp (powNat.comp (Primrec.const p) hf))
  have num := powInt counter_primrec
  have den : Primrec (fun n => (1 : Int) - (p : Int) ^ (x n + 1)) :=
    intAdd.comp (Primrec.const 1) (intNeg.comp (powInt (Primrec.succ.comp counter_primrec)))
  have tx := intAdd.comp num (intMul.comp (Primrec.const (phaseShift (boundaryPhase 1))) den)
  let s := Main.integerEncodedConfiguration halt
  refine (Primrec.of_equiv_iff intMatrixEquiv).mp ?_
  have entries := Primrec.pair (intMul.comp (Primrec.const s.x) den)
    (Primrec.pair (intNeg.comp (intMul.comp (Primrec.const s.x) tx))
    (Primrec.pair (intMul.comp (Primrec.const s.y) den)
      (intNeg.comp (intMul.comp (Primrec.const s.y) tx))))
  refine entries.of_eq fun n => ?_
  simp only [separator, intMatrixEquiv, Equiv.coe_fn_mk, integerRankOneMatrix, Main.integerEncodedConfiguration,
    intPolynomial, periodicIntegerDenominator, unaryDigits_length, s, x, p]
  rfl

theorem Book.no_decider (b : Book) :
    ¬ ∃ accepts : IntMatrix2 → Prop, ComputablePred accepts ∧
      ∀ m, m.RankOne → (accepts m ↔ IntegerMortal (m :: b.matrices)) := by
  rintro ⟨accepts, decidablePred, correct⟩
  apply SourceMachine.LeanWangMortality.mortalityFamily_not_computable_unconditional
  refine ComputablePred.computable_of_manyOneReducible (q := accepts) ?_ decidablePred
  refine ⟨separator, separator_primrec.to_comp, fun n => ?_⟩
  have rank : (separator n).RankOne := integerRankOneMatrix_rankOne
    (Main.integerEncodedConfiguration_nonzero _) (Main.integerEncodedConfiguration_nonzero _)
  rw [correct _ rank, b.mortal_iff]; exact Main.mortalityFamily_iff_u2Halts n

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
