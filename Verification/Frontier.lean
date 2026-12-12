import MatrixMortality.Undecidability.MortalityFrontier

/-! # Standard integer contracts for the nonplanar staircase -/

namespace Verification

open MatrixMortality.Undecidability

noncomputable example :
    PrimrecReduction CodeHalts (ScalarZeroProblem.HasZero (d := 3) (k := 2)) :=
  SignedQueue.scalar32Reduction

noncomputable example :
    PrimrecReduction CodeHalts (MortalityProblem.Mortal (d := 3) (k := 3)) :=
  SignedQueue.mortality33Reduction

noncomputable example :
    PrimrecReduction CodeHalts (MortalityProblem.Mortal (d := 4) (k := 2)) :=
  SignedQueue.mortality42Reduction

example (d k : ℕ) (h : (3 ≤ d ∧ 3 ≤ k) ∨ (4 ≤ d ∧ 2 ≤ k)) :
    ¬ComputablePred (MortalityProblem.Mortal (d := d) (k := k)) :=
  mortality_frontier h

end Verification
