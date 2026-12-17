import Planar.RelayFrontier
import MatrixMortality.Undecidability.MortalityDecision

/-!
# The decision boundary, excluding only the planar triple
-/

namespace Planar.Relay
open MatrixMortality Undecidability

noncomputable section
open Classical

namespace Search

/-- For positive dimension and alphabet size, apart from (2,3),
the decidable cases are exactly the first row, first column and (2,2).
The algorithms on that border are primitive recursive; the complementary
region is recursively enumerable complete by `frontier_complete`. -/
theorem mortality_table {d k : ℕ} (dimension : 0 < d) (letters : 0 < k)
    (known : d ≠ 2 ∨ k ≠ 3) :
    ComputablePred (@MortalityProblem.Mortal d k) ↔ d = 1 ∨ k = 1 ∨ d = 2 ∧ k = 2 := by
  constructor
  · intro decider
    by_contra interior
    exact frontier_undecidable (by omega) decider
  · intro border
    exact ⟨_,(mortality_decidable border).decide.to_comp⟩

end Search

end

end Planar.Relay
