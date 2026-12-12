import MatrixMortality.SingularReturnFamily
import MatrixMortality.Undecidability.Problems

/-!
# Primitive-recursive padding

Adjoining a zero block preserves every nonempty zero product. The entrywise padding map
is primitive recursive. Repeating the first generator increases the label count without
changing the set of products.
-/

namespace MatrixMortality.Undecidability.MortalityProblem

/-- Append an identically zero block and reindex to the canonical finite coordinates. -/
def pad {d k : Nat} (extra : Nat) (problem : MortalityProblem d k) :
    MortalityProblem (d + extra) k :=
  fun label => Matrix.reindex finSumFinEquiv finSumFinEquiv
    (zeroPad (κ := Fin extra) (problem label))

theorem pad_primrec (d k extra : Nat) :
    Primrec (pad (d := d) (k := k) extra) := by
  refine MortalityProblem.primrec _ (fun label row column => ?_)
  obtain ⟨sumRow, rfl⟩ := finSumFinEquiv.surjective row
  obtain ⟨sumColumn, rfl⟩ := finSumFinEquiv.surjective column
  cases sumRow with
  | inl sourceRow =>
      cases sumColumn with
      | inl sourceColumn =>
          exact (entry_primrec label sourceRow sourceColumn).of_eq fun problem => by
            simp [pad, zeroPad]
      | inr _ => exact (Primrec.const 0).of_eq fun problem => by simp [pad, zeroPad]
  | inr _ =>
      cases sumColumn with
      | inl _ => exact (Primrec.const 0).of_eq fun problem => by simp [pad, zeroPad]
      | inr _ => exact (Primrec.const 0).of_eq fun problem => by simp [pad, zeroPad]

/-- Padding is an exact reduction of the nonempty-product mortality predicate. -/
theorem pad_mortal_iff {d k : Nat} (extra : Nat) (problem : MortalityProblem d k) :
    (pad extra problem).Mortal ↔ problem.Mortal := by
  change IsMortal (Matrix.reindex finSumFinEquiv finSumFinEquiv ∘
    (zeroPad (κ := Fin extra) ∘ problem.matrix)) ↔ _
  rw [isMortal_reindex_iff, isMortal_zeroPad_iff]
  rfl

/-- Duplicate the first label and pad every generator by the same zero block.
The original alphabet must be nonempty. -/
def enlarge {d k D K : ℕ} (hd : d ≤ D) (hk : k ≤ K) (pos : 0 < k) :
    PrimrecReduction (Mortal (d := d) (k := k)) (Mortal (d := D) (k := K)) := by
  let extra := D - d
  have width : d + extra = D := Nat.add_sub_of_le hd
  rw [← width]
  let labels : Fin K → Fin k := fun i => if h : i.val < k then ⟨i.val, h⟩ else ⟨0, pos⟩
  have lift : Function.RightInverse (Fin.castLE hk) labels := by
    intro i
    simp [labels, i.isLt]
  refine ⟨fun problem => pad extra (problem ∘ labels), ?_, ?_⟩
  · exact (pad_primrec _ _ _).comp (primrec _ fun i row col => entry_primrec (labels i) row col)
  · intro problem
    rw [pad_mortal_iff]
    exact ReturnFamily.isMortal_comp_rightInverse_iff problem.matrix labels (Fin.castLE hk) lift

end MatrixMortality.Undecidability.MortalityProblem
