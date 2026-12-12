import MatrixMortality.ChangedSeparatorEffectivity
import MatrixMortality.Undecidability.MortalityPadding
import MatrixMortality.Undecidability.NearyProblems
import MatrixMortality.Undecidability.PairAlphabet

/-!
# Canonical two-matrix nine-dimensional mortality instances

This file relabels the effective changed-separator pair from its semantic `Option Unit`
alphabet to `Fin 2`, the transparent carrier of the encoded `M₉(2)` decision problem.
-/

namespace MatrixMortality
namespace Undecidability


/-- The two effective `9 × 9` integer matrices emitted by one restricted tag source. -/
noncomputable def nearyMortality92 (β : Nat) (body : List TagLetter) : Mortality92 :=
  fun label =>
    ChangedSeparatorRealization.effectiveIntegralGenerator β body
      (changedSeparatorLabelOfFin label)

/-- Every entry of the canonical nine-dimensional pair is primitive recursive in the source
body. -/
private theorem nearyMortality92_entry_primrec (β : Nat) (label : Fin 2)
    (row column : Fin 9) :
    Primrec fun body => nearyMortality92 β body label row column := by
  fin_cases label
  · simpa [nearyMortality92, changedSeparatorLabelOfFin] using
      ChangedSeparatorRealization.effectiveIntegralGenerator_entry_primrec
        β none row column
  · simpa [nearyMortality92, changedSeparatorLabelOfFin] using
      ChangedSeparatorRealization.effectiveIntegralGenerator_entry_primrec
        β (some ()) row column

/-- The nine-dimensional pair is primitive recursive in the variable source body. -/
theorem nearyMortality92_primrec (β : Nat) :
    Primrec (nearyMortality92 β) := by
  apply MortalityProblem.primrec
  exact nearyMortality92_entry_primrec β

theorem nearyMortality92_mortal_iff_tagHaltsFrom (β : Nat)
    (body : List TagLetter) (β_large : 2 < β)
    (body_long : β - 1 ≤ body.length)
    (body_divisible : β - 1 ∣ body.length) (b_mem : .b ∈ body) :
    (nearyMortality92 β body).Mortal ↔
      TagHaltsFrom β (tagOutput body) (body.drop (β - 1) ++ [.b]) := by
  rw [show (nearyMortality92 β body).Mortal =
      IsMortal
        (ChangedSeparatorRealization.effectiveIntegralGenerator β body ∘
          changedSeparatorLabelOfFin) by rfl]
  change IsMortal
      (ChangedSeparatorRealization.effectiveIntegralGenerator β body ∘
        changedSeparatorFinEquiv) ↔ _
  rw [isMortal_comp_equiv
    (ChangedSeparatorRealization.effectiveIntegralGenerator β body)
    changedSeparatorFinEquiv]
  exact
    ChangedSeparatorRealization.effectiveIntegralGenerator_mortal_iff_tagHaltsFrom
      β body β_large body_long body_divisible b_mem

/-- The effective nine-dimensional pair padded by an identically zero block of dimension
`extra`. -/
noncomputable def nearyMortality9Plus (extra β : Nat) (body : List TagLetter) :
    MortalityProblem (9 + extra) 2 :=
  MortalityProblem.pad extra (nearyMortality92 β body)

theorem nearyMortality9Plus_primrec (extra β : Nat) :
    Primrec (nearyMortality9Plus extra β) :=
  (MortalityProblem.pad_primrec 9 2 extra).comp (nearyMortality92_primrec β)

/-- Every zero-padded nine-dimensional pair is mortal exactly when its source tag instance
halts. -/
theorem nearyMortality9Plus_mortal_iff_tagHaltsFrom (extra β : Nat)
    (body : List TagLetter) (β_large : 2 < β)
    (body_long : β - 1 ≤ body.length)
    (body_divisible : β - 1 ∣ body.length) (b_mem : .b ∈ body) :
    (nearyMortality9Plus extra β body).Mortal ↔
      TagHaltsFrom β (tagOutput body) (body.drop (β - 1) ++ [.b]) := by
  rw [nearyMortality9Plus, MortalityProblem.pad_mortal_iff]
  exact nearyMortality92_mortal_iff_tagHaltsFrom β body β_large body_long
    body_divisible b_mem

end Undecidability
end MatrixMortality
