import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Constructions.SumProd

/-!
# Independent coordinates of a minimal orbit

A sequence of words contracts some coordinates to a fixed value
while returning the rest to the identity. On a compact minimal set
the returning coordinates are then independent of the first block.
-/

namespace MatrixMortality.PrimeCylinder

open Filter Set
open scoped Topology

variable {M I : Type*} [TopologicalSpace M] [CompactSpace M] {move : I → M → M}

/-- A point to avoid in an infinite coordinate removes no open set.
An open set on which the coordinate was constant would have finitely
many preimages covering M, each with constant coordinate. -/
theorem avoid {X : Type*} {view : M → X}
    (cont : ∀ i, Continuous (move i)) (minimal : ∀ m, DenseRange (fun i => move i m))
    (cancel : ∀ i a b, view (move i a) = view (move i b) → view a = view b)
    (many : (range view).Infinite) (x : X) : Dense {m | view m ≠ x} := by
  refine dense_iff_inter_open.mpr (fun U ho ne => ?_)
  by_contra empty
  have constant (m : M) (hm : m ∈ U) : view m = x := by
    by_contra diff
    exact empty ⟨m, hm, diff⟩
  let cover (i : I) := move i ⁻¹' U
  have covers : univ ⊆ ⋃ i, cover i := by
    intro m _
    obtain ⟨i, hi⟩ := (minimal m).exists_mem_open ho ne
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover cover
    (fun i => ho.preimage (cont i)) covers
  have few (i : I) : (view '' cover i).Finite := by
    refine Set.Subsingleton.finite ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact cancel i a b ((constant _ ha).trans (constant _ hb).symm)
  refine many ((s.finite_toSet.biUnion (t := fun i => view '' cover i)
    (fun i _ => few i)).subset ?_)
  rintro _ ⟨m, rfl⟩
  obtain ⟨i, hi, hm⟩ := mem_iUnion₂.mp (hs (mem_univ m))
  exact mem_iUnion₂.mpr ⟨i, hi, m, hm, rfl⟩

variable {A B : Type*} [TopologicalSpace A] [T2Space A] [TopologicalSpace B] [T2Space B]

/-- B is the projected orbit, so surjectivity of the actions on B
is enough. The actions on M and on the first projection need not be
surjective. -/
theorem cylinder {base : M → A} {view : M → B} {good : Set M} {p : A} {power : ℕ → I}
    (hb : Continuous base) (hv : Continuous view) (onto : Function.Surjective view)
    (minimal : ∀ m, DenseRange (fun i => move i m))
    (fixed : ∀ i a b, base a = base b → base (move i a) = base (move i b))
    (lift : ∀ i y, ∃ z, ∀ m, view m = z → view (move i m) = y)
    (dense : Dense good)
    (pin : ∀ m ∈ good, Tendsto (fun n => base (move (power n) m)) atTop (𝓝 p))
    (restore : ∀ m ∈ good, Tendsto (fun n => view (move (power n) m)) atTop (𝓝 (view m)))
    (x : M) (y : B) : ∃ z, base z = base x ∧ view z = y := by
  let J := range (fun m => (base m, view m))
  have closed : IsClosed J := (isCompact_range (hb.prodMk hv)).isClosed
  have full (b : B) : (p, b) ∈ J := by
    have extend : good ⊆ (fun m => (p, view m)) ⁻¹' J := by
      intro m hm
      exact closed.mem_of_tendsto ((pin m hm).prodMk_nhds (restore m hm))
        (Eventually.of_forall (fun n => ⟨move (power n) m, rfl⟩))
    obtain ⟨m, rfl⟩ := onto b
    exact closure_minimal extend (closed.preimage (continuous_const.prodMk hv)) (dense m)
  obtain ⟨start, eq⟩ := full y
  have anchor : base start = p := congrArg Prod.fst eq
  have extend : range (fun i => move i start) ⊆ (fun m => (base m, y)) ⁻¹' J := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨b, hb⟩ := lift i y
    obtain ⟨z, hz⟩ := full b
    have here : base z = p := congrArg Prod.fst hz
    exact ⟨move i z, Prod.ext (fixed i z start (here.trans anchor.symm))
      (hb z (congrArg Prod.snd hz))⟩
  obtain ⟨z, hz⟩ := closure_minimal extend (closed.preimage (hb.prodMk continuous_const))
    (minimal start x)
  exact ⟨z, congrArg Prod.fst hz, congrArg Prod.snd hz⟩

end MatrixMortality.PrimeCylinder
