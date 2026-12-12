import MatrixMortality.Undecidability.UniversalBinary
import MatrixMortality.Undecidability.UniversalPacking
import MatrixMortality.Undecidability.UniversalMortality52
import Verification.M35
import Verification.M44
import Verification.M92
import Verification.M82
import Verification.RationalBlock

/-!
# Earlier mortality bounds

These routes remain checked for their own constructions and restricted
families. None of them is a prerequisite for Verification.Frontier.
-/

open MatrixMortality.Undecidability

noncomputable example :
    PrimrecReduction CodeHalts (MortalityProblem.Mortal (d := 5) (k := 2)) :=
  UniversalNeary.mortality52Reduction
