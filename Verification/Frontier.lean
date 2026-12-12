import MatrixMortality.Undecidability.MortalityFrontier

/-! # Standard integer contracts for the nonplanar staircase -/

namespace Verification

open MatrixMortality.Undecidability

noncomputable example :
    PrimrecReduction CodeHalts (MortalityProblem.Mortal (d := 5) (k := 2)) :=
  UniversalNeary.mortality52Reduction

example (d k : ℕ) (h : (3 ≤ d ∧ 4 ≤ k) ∨ (4 ≤ d ∧ 3 ≤ k) ∨ (5 ≤ d ∧ 2 ≤ k)) :
    ¬ComputablePred (MortalityProblem.Mortal (d := d) (k := k)) :=
  mortality_frontier h

end Verification
