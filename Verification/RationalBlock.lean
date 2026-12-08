import MatrixMortality.Undecidability.UniversalMortality62

/-! # Fixed standard-integer contracts for the rational block reductions -/

namespace Verification

open MatrixMortality.Undecidability

noncomputable example :
    PrimrecReduction CodeHalts (MortalityProblem.Mortal (d := 3) (k := 4)) :=
  UniversalNeary.mortality34Reduction

noncomputable example :
    PrimrecReduction CodeHalts (MortalityProblem.Mortal (d := 4) (k := 3)) :=
  UniversalNeary.mortality43Reduction

noncomputable example :
    PrimrecReduction CodeHalts (MortalityProblem.Mortal (d := 6) (k := 2)) :=
  UniversalNeary.mortality62Reduction

end Verification
