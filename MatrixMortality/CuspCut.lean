import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff

/-!
# Finite changes of frame for a forward orbit

A proper forward monoid has a right ideal missing every edge
that crosses a given finite cut. For projective matrices, a change
of sign of the dot product of two rows bounds the product of their
lengths. On a compact space of directions, finitely many prefixes
then suffice to separate a limiting image and kernel simultaneously.
-/

namespace MatrixMortality.CuspCut

section Words

variable {G : Type*} [Group G] {M : Submonoid G}

private theorem avoid {D : Set G} (small : D.Finite) {a : G} (step : a ∈ M)
    (oneWay : a⁻¹ ∉ M) : ∃ w ∈ M, ∀ u ∈ M, w*u ∉ D := by
  let cone (x : G) := {y : G | ∃ v ∈ M, x*v = y}
  by_cases touched : (D ∩ (M : Set G)).Nonempty
  · obtain ⟨x, hx⟩ := Set.Finite.exists_minimalFor cone _ (small.inter_of_left _) touched
    refine ⟨x*a, M.mul_mem hx.1.2 step, ?_⟩
    intro u pos hit
    have tail : cone (x*a*u) ⊆ cone x := by
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨a*u*v, M.mul_mem (M.mul_mem step pos) hv, by simp only [mul_assoc]⟩
    have same := hx.le_of_le ⟨hit, M.mul_mem (M.mul_mem hx.1.2 step) pos⟩ tail
    obtain ⟨v, hv, loop⟩ := same (show x ∈ cone x from ⟨1, M.one_mem, mul_one x⟩)
    have undo : u*v = a⁻¹ := by
      have cancel : a*(u*v) = 1 := mul_left_cancel (a := x) (by
        simpa only [← mul_assoc, mul_one] using loop)
      exact eq_inv_of_mul_eq_one_right cancel
    exact oneWay (undo ▸ M.mul_mem pos hv)
  · refine ⟨1, M.one_mem, ?_⟩
    intro u pos hit
    exact touched ⟨1*u, hit, M.mul_mem M.one_mem pos⟩

/-- After some prefix, no continuation can change sides. Only edges
of the original generators have to be tested for crossing. -/
theorem oneSide {A : Set G} {c : G → Prop} {a : G}
    (step : a ∈ Submonoid.closure A) (oneWay : a⁻¹ ∉ Submonoid.closure A)
    (cut : {x ∈ Submonoid.closure A | ∃ y ∈ A, ¬ (c (x*y) ↔ c x)}.Finite) :
    ∃ w ∈ Submonoid.closure A, ∀ u ∈ Submonoid.closure A, c (w*u) ↔ c w := by
  let S := Submonoid.closure A
  obtain ⟨w, start, miss⟩ := avoid cut step oneWay
  have same {v : G} (path : v ∈ S) : ∀ u ∈ S, c (w*u*v) ↔ c (w*u) := by
    induction path using Submonoid.closure_induction with
    | mem y gen =>
      intro u pos
      exact of_not_not fun flip => miss u pos ⟨S.mul_mem start pos, y, gen, flip⟩
    | one => simp
    | mul x y hx _ left right =>
      intro u pos
      rw [← mul_assoc, mul_assoc w u x]
      exact (right (u*x) (S.mul_mem pos hx)).trans (by simpa only [mul_assoc] using left u pos)
  exact ⟨w, start, fun u path => by simpa only [mul_one] using same path 1 S.one_mem⟩

end Words

/-- Rows (a,b) and (c,d) change sides on right multiplication by
[x,y;z,t]. Their squared length product is bounded in terms of
their determinant and the multiplying matrix alone. -/
theorem crossing {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b c d x y z t : R)
    (flip : (a*c+b*d)*((a*x+b*z)*(c*x+d*z)+(a*y+b*t)*(c*y+d*t)) ≤ 0) :
    4*(x*t-y*z)^2*((a^2+b^2)*(c^2+d^2)) ≤
      (x^2+y^2+z^2+t^2)^2*(a*d-b*c)^2 := by
  let s := x^2+y^2+z^2+t^2
  let e := (a*x+b*z)*(c*x+d*z)+(a*y+b*t)*(c*y+d*t)
  let k := 2*(x*z+y*t)*(a*c-b*d)-(x^2+y^2-z^2-t^2)*(a*d+b*c)
  have hs : 0 ≤ 4*s := by
    unfold s
    positivity
  calc
    _ ≤ 4*(x*t-y*z)^2*((a^2+b^2)*(c^2+d^2)) + k^2 + 4*e^2 :=
      (le_add_of_nonneg_right (sq_nonneg k)).trans (le_add_of_nonneg_right (by positivity))
    _ = s^2*(a*d-b*c)^2 + 4*s*((a*c+b*d)*e) := by
      unfold s k e
      ring
    _ ≤ _ := add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hs flip)

section Directions

variable {G P : Type*} [Group G] [TopologicalSpace P] [T2Space P] [CompactSpace P]
  [MulAction G P] [ContinuousConstSMul G P] {M : Submonoid G}

/-- Finitely many forward changes of frame suffice. One of them
omits the desired image direction from its closed set of limits
while sending all marked directions away from the kernel. -/
theorem frames (cone : G → Set P) (closed : ∀ g, IsClosed (cone g))
    (nest : ∀ f ∈ M, ∀ g ∈ M, cone (f*g) ⊆ cone f)
    (missing : ∀ a, ∃ f ∈ M, a ∉ cone f)
    (orbit : ∀ b : P, {z | ∃ m ∈ M, m⁻¹ • b = z}.Infinite) (n : ℕ) :
    ∃ F : Finset M, ∀ (a b : P) (e : Fin n → P),
      ∃ f ∈ F, a ∉ cone f.val ∧ ∀ i, f.val • e i ≠ b := by
  let U (f : M) : Set (P × P × (Fin n → P)) :=
    {x | x.1 ∉ cone f.val} ∩ ⋂ i, {x | f.val • x.2.2 i ≠ x.2.1}
  have opened (f : M) : IsOpen (U f) := by
    refine ((closed f.val).isOpen_compl.preimage continuous_fst).inter
      (isOpen_iInter_of_finite fun i => ?_)
    have ev : Continuous fun x : P × P × (Fin n → P) => x.2.2 i :=
      (continuous_apply i).comp continuous_snd.snd
    exact (isClosed_eq ((continuous_const_smul f.val).comp ev) continuous_snd.fst).isOpen_compl
  have covers : Set.univ ⊆ ⋃ f, U f := by
    rintro ⟨a,b,e⟩ _
    obtain ⟨f, pos, skip⟩ := missing a
    obtain ⟨_, ⟨m, hm, rfl⟩, free⟩ :=
      (orbit (f⁻¹ • b)).exists_notMem_finite (Set.finite_range e)
    refine Set.mem_iUnion.mpr ⟨⟨f*m, M.mul_mem pos hm⟩, fun ha => skip (nest f pos m hm ha),
      Set.mem_iInter.mpr fun i => ?_⟩
    intro eq
    exact free ⟨i, (inv_smul_eq_iff.mpr (inv_smul_eq_iff.mpr
      (by simpa only [mul_smul] using eq.symm))).symm⟩
  obtain ⟨F, cover⟩ := isCompact_univ.elim_finite_subcover U opened covers
  refine ⟨F, ?_⟩
  intro a b e
  obtain ⟨f, mem, ha, he⟩ := Set.mem_iUnion₂.mp (cover (Set.mem_univ (a,b,e)))
  exact ⟨f, mem, ha, Set.mem_iInter.mp he⟩

end Directions

end MatrixMortality.CuspCut
