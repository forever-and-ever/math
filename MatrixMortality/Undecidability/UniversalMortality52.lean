import MatrixMortality.FiveState.Pair
import MatrixMortality.Undecidability.PairAlphabet
import MatrixMortality.Undecidability.UniversalRationalBlock

/-!
# Mortality of two five-dimensional integer matrices is undecidable

The ratio, the clock and the plane at wait zero are fixed. Only the odd
output channel reads the input program. Evaluate its two entries as effective
fractions, multiply the factors, then clear each generator independently.
-/

namespace MatrixMortality.FiveState.Radix

open RationalBlock

private noncomputable def constQ (x : ℚ) : Fraction :=
  (EffectiveFraction.ofNat x.num.toNat - EffectiveFraction.ofNat (-x.num).toNat) /
    EffectiveFraction.ofNat x.den

private theorem value_constQ (x : ℚ) (body : List TagLetter) :
    (constQ x).value body = x := by
  have num : (x.num.toNat : ℚ) - (-x.num).toNat = x.num := by
    exact_mod_cast Int.toNat_sub_toNat_neg x.num
  simp [constQ, num, Rat.num_div_den]

variable (c : Radix)

private noncomputable def oddPlace : Fraction :=
  power c.p _ (output_primrec .c) / power c.q _ (output_primrec .c)

private noncomputable def oddBill : Fraction :=
  spelling c.p c.q bit _ (output_primrec .c) + (1 - c.oddPlace) / constQ c.D

private noncomputable def port (i : Fin 3) (j : Fin 5) : Fraction :=
  if j = 3 then ![c.oddBill/c.oddPlace, 0, 1/c.oddPlace] i
  else constQ (c.unload [] i j)

private theorem port_value (body : List TagLetter) (i : Fin 3) (j : Fin 5) :
    (c.port i j).value body = c.unload body i j := by
  have place : c.oddPlace.value body = c.r ^ (output body .c).length := by
    simp [oddPlace, power, r, div_pow]
  have cost : c.oddBill.value body = c.bill (output body .c) := by
    simp [oddBill, place, value_constQ, spelling_value, Nat.zero_lt_of_lt c.q_pos,
      bill, letters, r]
  fin_cases i <;> fin_cases j <;> simp [port, place, cost, value_constQ, unload]

/-- Unreduced effective pair evaluated on the tag body. -/
noncomputable def chart : Option Unit → Square (Fin 5) Fraction
  | some _ => fun i j => constQ (c.clock i j)
  | none => fun i j =>
    constQ (c.load i 0) * c.port 0 j +
    constQ (c.load i 1) * c.port 1 j +
    constQ (c.load i 2) * c.port 2 j

theorem chart_value (body : List TagLetter) :
    EffectiveMatrix.value c.chart body = c.pair body := by
  funext label i j
  cases label with
  | some u => exact value_constQ _ _
  | none =>
    change (c.chart none i j).value body = (c.load * c.unload body) i j
    simp [chart, port_value, value_constQ, Matrix.mul_apply, Fin.sum_univ_succ, add_assoc]

end MatrixMortality.FiveState.Radix

namespace MatrixMortality.Undecidability.UniversalNeary

private theorem calibrated : ∃ c : FiveState.Radix, c.b = source.width - 1 := by
  have size : source.width = 10 * UniversalTwoTag.source.period := rfl
  have positive := UniversalTwoTag.source.period_pos
  exact FiveState.Radix.exists_of_width _ (by omega) (Nat.odd_iff.mpr (by omega))

/-- Primitive-recursive reduction to ordinary integer mortality for two 5 × 5 matrices. -/
noncomputable def mortality52Reduction :
    PrimrecReduction CodeHalts (MortalityProblem.Mortal (d := 5) (k := 2)) := by
  let c := Classical.choose calibrated
  have size : c.b = source.width - 1 := Classical.choose_spec calibrated
  have width := source.width_large
  refine sourceReduction changedSeparatorFinEquiv c.chart (fun index => ?_)
  have long : c.b ≤ (source.body index).length := size ▸ source.body_long index
  rw [c.chart_value, c.pair_iff, c.mortal_iff_match long (source.body_head_b index),
    size, Nat.sub_add_cancel (by omega : 1 ≤ source.width)]

theorem mortality52_not_computable : ¬ComputablePred (MortalityProblem.Mortal (d := 5) (k := 2)) :=
  mortality52Reduction.target_not_computable codeHalts_not_computable

end MatrixMortality.Undecidability.UniversalNeary
