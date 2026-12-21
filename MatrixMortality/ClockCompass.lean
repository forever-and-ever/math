import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Defs

/-!
# A second weight for the clock spacing test

Positions are the ordinary polynomial degrees after separating the
monomials. Give each position a second, possibly negative, weight.
A shift toward smaller weights exposes a position of the top row
alone. This supplies the witness in ClockMesh.Step.guard even when
the corresponding change of coordinates is a fork.
-/

namespace MatrixMortality.ClockCompass

variable {K : Type*} [Field K] {w : ℕ → ℤ} {f g u : ℕ → K} {h k : ℤ}

/-- Unoccupied positions place no restriction on the weight function. -/
def Above (w : ℕ → ℤ) (h : ℤ) (f : ℕ → K) : Prop :=
  ∀ ⦃i⦄, f i ≠ 0 → h ≤ w i

/-- A change of coordinates does not introduce any lower position. -/
theorem Above.combine (hf : Above w h f) (hg : Above w h g) (a b : K) :
    Above w h (fun i => a*f i + b*g i) := by
  intro i live
  by_contra low
  have empty : f i = 0 := Classical.byContradiction fun hit => low (hf hit)
  have blank : g i = 0 := Classical.byContradiction fun hit => low (hg hit)
  exact live (by simp only [empty, blank, mul_zero, add_zero])

/-- Shift by e positions and change the second weight by k. -/
structure Slide (w : ℕ → ℤ) (f u : ℕ → K) (e : ℕ) (k : ℤ) : Prop where
  start : ∀ i, i < e → u i = 0
  move : ∀ i, u (i+e) = f i
  charge : ∀ i, f i ≠ 0 → w (i+e) = w i + k

variable {e : ℕ} (s : Slide w f u e k)

include s

theorem Slide.bound (hf : Above w h f) (hg : Above w h g) :
    Above w (h + min k 0) u ∧ Above w (h + min k 0) g := by
  constructor
  · intro i live
    have le : e ≤ i := not_lt.mp fun small => live (s.start i small)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' le
    have hit : f j ≠ 0 := (s.move j) ▸ live
    rw [s.charge j hit]
    exact add_le_add (hf hit) (min_le_left _ _)
  · intro i live
    exact (add_le_of_nonpos_right (min_le_right k 0)).trans (hg live)

/-- A nonzero sum on the lowest layer before a negative shift gives
a top-only coefficient in the ordinary grading after the shift. -/
theorem Slide.expose (hg : Above w h g) (down : k < 0)
    (layer : Finset ℕ) (low : ∀ i ∈ layer, w i = h) (live : ∑ i ∈ layer, f i ≠ 0) :
    ∃ i, w i = h + k ∧ u i ≠ 0 ∧ g i = 0 := by
  have found : ∃ i ∈ layer, f i ≠ 0 := by
    by_contra! empty
    exact live (Finset.sum_eq_zero empty)
  obtain ⟨i, hi, hit⟩ := found
  have weight := (s.charge i hit).trans (congrArg (· + k) (low i hi))
  refine ⟨i+e, weight, (s.move i).trans_ne hit, ?_⟩
  by_contra both
  exact (add_lt_of_neg_right h down).not_ge ((hg both).trans_eq weight)

end MatrixMortality.ClockCompass
