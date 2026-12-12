import MatrixMortality.Undecidability.MortalityPadding
import MatrixMortality.Undecidability.UniversalMortality52

/-!
# The upward closure of the nonplanar mortality bounds

Only the three minimal families are needed. In particular, this proof does not
import the older binary realizations in six, eight, nine or ten dimensions.
-/

namespace MatrixMortality.Undecidability

open UniversalNeary

private theorem above {d k D K : ℕ} (hd : d ≤ D) (hk : k ≤ K) (pos : 0 < k)
    (hard : ¬ComputablePred (MortalityProblem.Mortal (d := d) (k := k))) :
    ¬ComputablePred (MortalityProblem.Mortal (d := D) (k := K)) :=
  (MortalityProblem.enlarge hd hk pos).target_not_computable hard

/-- Undecidability at every point on or above the nonplanar staircase. -/
theorem mortality_frontier {d k : ℕ}
    (covered : (3 ≤ d ∧ 4 ≤ k) ∨ (4 ≤ d ∧ 3 ≤ k) ∨ (5 ≤ d ∧ 2 ≤ k)) :
    ¬ComputablePred (MortalityProblem.Mortal (d := d) (k := k)) := by
  rcases covered with ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩
  · exact above hd hk (by decide) mortality34_not_computable
  · exact above hd hk (by decide) mortality43_not_computable
  · exact above hd hk (by decide) mortality52_not_computable

end MatrixMortality.Undecidability
