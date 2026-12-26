import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Recurrence of two separated gaps

A mark in each complementary arc keeps two points in distinct
components. At small separations a return expanding at a mark
can double the distance. Only the states above the separation
threshold need have relatively compact orbit.
-/

namespace MatrixMortality.GapFork

open Set

/-- A proper nonempty consecutive segment in a finite cyclic order
separates any two distinct marks after a rotation. Only uniqueness of
the exit in the circular order is needed. -/
theorem split {G : Type*} [AddCommGroup G] {U : Set G} {s i : G}
    (edge : i ∈ U ∧ i + s ∉ U) (only : ∀ j ∈ U, j + s ∉ U → j = i)
    {x y : G} (ne : x ≠ y) :
    ∃ k : G, ¬(x + k ∈ U ↔ y + k ∈ U) := by
  by_contra! same
  let k := i - x
  have atEdge : x + k = i := add_sub_cancel _ _
  have inside := (same k).mp (atEdge.symm ▸ edge.1)
  have outside : y + k + s ∉ U := by
    intro mem
    have other := (same (k+s)).mpr ((add_assoc y k s) ▸ mem)
    exact edge.2 (by simpa only [← add_assoc, atEdge] using other)
  exact ne (add_right_cancel (atEdge.trans (only _ inside outside).symm))

variable {X I : Type*} {R : X → X → Prop} {d : X → ℝ} {δ : ℝ}

private theorem escape (chain : ∀ {a b c}, R a b → R b c → R a c) (pos : ∀ a, 0 < d a)
    (step : ∀ a, ∃ b, R a b ∧ (d a < δ → 2 * d a ≤ d b)) (a : X) :
    ∃ b, R a b ∧ δ ≤ d b := by
  obtain ⟨x, h, _⟩ := step a
  obtain ⟨n, large⟩ := pow_unbounded_of_one_lt (δ / d x) (by norm_num : (1 : ℝ) < 2)
  have climb (m : ℕ) : ∃ b, R a b ∧ (δ ≤ d b ∨ 2 ^ m * d x ≤ d b) := by
    induction m with
    | zero => exact ⟨x, h, Or.inr (by simp)⟩
    | succ m ih =>
      obtain ⟨y, hy, short⟩ := ih
      by_cases far : δ ≤ d y
      · exact ⟨y, hy, Or.inl far⟩
      obtain ⟨z, hz, grow⟩ := step y
      refine ⟨z, chain hy hz, Or.inr ?_⟩
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left (short.resolve_left far)
        (by norm_num : (0 : ℝ) ≤ 2)).trans (grow (lt_of_not_ge far))
  obtain ⟨b, move, bound⟩ := climb n
  exact ⟨b, move, bound.elim id (le_trans ((div_lt_iff₀ (pos x)).mp large).le)⟩

/-- A positive-length word returns an ordered pair of component labels.
The relation is transitive, not required to be reflexive. -/
theorem recurrence [TopologicalSpace X] [TopologicalSpace I] [DiscreteTopology I]
    (chain : ∀ {a b c}, R a b → R b c → R a c) (pos : ∀ a, 0 < d a)
    (step : ∀ a, ∃ b, R a b ∧ (d a < δ → 2 * d a ≤ d b))
    (gap : X → I) (lc : Continuous gap) (x : X)
    (compact : IsCompact (closure {b | R x b ∧ δ ≤ d b})) :
    ∃ a b, R x a ∧ R a b ∧ δ ≤ d a ∧ δ ≤ d b ∧ gap a = gap b := by
  choose jump move wide using escape (R := R) chain pos step
  let path (n : ℕ) := jump^[n] x
  have next (n : ℕ) : path (n+1) = jump (path n) := Function.iterate_succ_apply' jump n x
  have later (i j : ℕ) (lt : i < j) : R (path i) (path j) := by
    induction j, lt using Nat.le_induction with
    | base => rw [next]; exact move _
    | succ j _ ih => rw [next]; exact chain ih (move _)
  have reach (n : ℕ) : R x (path (n+1)) ∧ δ ≤ d (path (n+1)) :=
    ⟨later 0 _ (Nat.succ_pos n), by rw [next]; exact wide _⟩
  have inRange : MapsTo (fun n => gap (path (n+1))) univ
      (gap '' closure {b | R x b ∧ δ ≤ d b}) :=
    fun n _ => ⟨_, subset_closure (reach n), rfl⟩
  obtain ⟨i, _, j, _, ne, same⟩ := infinite_univ.exists_ne_map_eq_of_mapsTo
    inRange (compact.image lc).finite_of_discrete
  rcases ne.lt_or_gt with ij | ji
  · exact ⟨_, _, (reach i).1, later _ _ (Nat.succ_lt_succ ij), (reach i).2, (reach j).2, same⟩
  · exact ⟨_, _, (reach j).1, later _ _ (Nat.succ_lt_succ ji), (reach j).2, (reach i).2, same.symm⟩

end MatrixMortality.GapFork
