import MatrixMortality.Echo.Integral
import MatrixMortality.Echo.Source

/-!
# Mortality of three 3 × 3 integer matrices

Two fixed triangular generators and a single varying rank-one separator
suffice. Underlying this is nonempty scalar zero reachability with fixed
controls and fixed row.
-/

namespace MatrixMortality.Undecidability
open Echo

namespace SignedQueue

variable (p : Beacon) (w : List ℕ) (valid : ∀ a ∈ w, a<p.period)

include valid in
theorem scalar_star :
    (p.instanceOf (p.initial w)).HasZeroStar ↔ Ends p.emit 0 w := by
  rw [← p.scalar w valid]
  constructor
  · rintro ⟨l,zero⟩
    exact ⟨_,(p.scalar_word _ l).mp zero⟩
  · rintro ⟨l,zero⟩
    refine ⟨l.map finTwoEquiv.symm,(p.scalar_word _ _).mpr ?_⟩
    simpa using zero

include valid in
theorem empty_ne (live : w≠[]) :
    (p.instanceOf (p.initial w)).coefficient [] ≠ 0 := by
  intro bad
  have accept := (p.scalar_word _ _).mp bad
  rw [bridgeScalar,List.map_nil,wordProduct_nil,Matrix.one_mulVec] at accept
  have hit : p.Match p.scale 0 (p.initial w) [] 0 := by
    simp [Beacon.Match,Beacon.noise,Beacon.phase,RationalBlock.value,gain,pulse]
    simp [Beacon.start,Beacon.row,dotProduct,Fin.sum_univ_succ] at accept
    linear_combination accept
  have empty := hit.stop (p.long w) p.b_pos
  exact live ((p.initial_nodes w valid).symm.trans empty)

/-- This particular family has a common row and two common control matrices. -/
noncomputable def scalar32Reduction :
    PrimrecReduction CodeHalts (ScalarZeroProblem.HasZero (d := 3) (k := 2)) := by
  let src := Echo.source
  let b := src.table
  refine ⟨fun i => b.instanceOf (b.initial (src.word i)),
    b.effective_scalar.comp src.effective,fun i => ?_⟩
  rw [ScalarZeroProblem.hasZero_iff_hasZeroStar_of_empty_ne _
    (empty_ne b _ (src.valid i) (src.live i)),scalar_star b _ (src.valid i)]
  exact src.terminates i

/-- The two ordinary matrices and the separator row are independent of the input. -/
noncomputable def mortality33Reduction :
    PrimrecReduction CodeHalts (MortalityProblem.Mortal (d := 3) (k := 3)) := by
  let src := Echo.source
  let b := src.table
  refine ⟨fun i => b.triple (b.initial (src.word i)),
    b.effective_triple.comp src.effective,fun i => ?_⟩
  rw [b.triple_iff,scalar_star b _ (src.valid i)]
  exact src.terminates i

theorem scalar32_not_computable :
    ¬ComputablePred (ScalarZeroProblem.HasZero (d := 3) (k := 2)) :=
  scalar32Reduction.target_not_computable codeHalts_not_computable

theorem mortality33_not_computable :
    ¬ComputablePred (MortalityProblem.Mortal (d := 3) (k := 3)) :=
  mortality33Reduction.target_not_computable codeHalts_not_computable

end SignedQueue
end MatrixMortality.Undecidability
