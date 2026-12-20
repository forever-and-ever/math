import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Basic

/-!
# Positive descent for two local lengths

When both letters are hyperbolic, shorten the longer one by multiplying
on the left by the shorter. Each change preserves the group and keeps
the letters positive. After the first shortening, the inverse product
is at least as long as the sum of the new lengths.
-/

namespace MatrixMortality.PrimeDescent

variable {G : Type*} [Group G] {x y a b : G}

/-- Swaps and positive elementary Nielsen moves from the original pair. -/
inductive Basis (x y : G) : G → G → Prop
  | letters : Basis x y x y
  | swap {a b : G} : Basis x y a b → Basis x y b a
  | cut {a b : G} : Basis x y a b → Basis x y a (a*b)

/-- A word spelling a group element. False selects the first letter. -/
def spell (x y : G) (w : List Bool) : G :=
  (w.map (fun bit => if bit then y else x)).prod

private theorem join (x y : G) (u v : List Bool) :
    spell x y (u ++ v) = spell x y u * spell x y v := by
  simp [spell]

private theorem Basis.words (p : Basis x y a b) :
    ∃ u v, spell x y u = a ∧ spell x y v = b ∧ ∀ bit : Bool, bit ∈ u ∨ bit ∈ v := by
  induction p with
  | letters =>
    refine ⟨[false], [true], by simp [spell], by simp [spell], ?_⟩
    intro bit
    cases bit <;> simp
  | swap _ ih =>
    obtain ⟨u, v, hu, hv, cover⟩ := ih
    exact ⟨v, u, hv, hu, fun bit => (cover bit).symm⟩
  | cut _ ih =>
    obtain ⟨u, v, hu, hv, cover⟩ := ih
    exact ⟨u, u ++ v, hu, by rw [join, hu, hv],
      fun bit => .inr (List.mem_append.mpr (cover bit))⟩

theorem Basis.mixed (p : Basis x y a b) :
    ∃ w, spell x y w = a*b ∧ false ∈ w ∧ true ∈ w := by
  obtain ⟨u, v, hu, hv, cover⟩ := p.words
  exact ⟨u ++ v, by rw [join, hu, hv], List.mem_append.mpr (cover false),
    List.mem_append.mpr (cover true)⟩

variable (length : G → ℕ)

/-- Both generators remain hyperbolic. A zero product length detects
compact powers; strict inequalities detect short overlap. -/
def Stop (a b : G) : Prop :=
  0 < length a ∧ 0 < length b ∧
    (length (a*b) = 0 ∨
      (length b < length a + length (a*b) ∧ length a < length b + length (a*b)))

private theorem shorten {a b : G} (turn : ∀ a b, length (a*b) = length (b*a))
    (p : Basis x y a b) (ha : 0 < length a) (hb : 0 < length b)
    (mark : (a = x ∧ b = y) ∨ length a + length b ≤ length (a⁻¹*b)) :
    ∃ c d, Basis x y c d ∧ Stop length c d ∧
      ((c = x ∧ d = y) ∨ length c + length d ≤ length (c⁻¹*d)) := by
  by_cases zero : length (a*b) = 0
  · exact ⟨a, b, p, ⟨ha, hb, .inl zero⟩, mark⟩
  by_cases first : length a + length (a*b) ≤ length b
  · have pos : 0 < length (a*b) := Nat.pos_of_ne_zero zero
    exact shorten turn p.cut ha pos (.inr (by rw [inv_mul_cancel_left]; exact first))
  by_cases second : length b + length (a*b) ≤ length a
  · have pos : 0 < length (b*a) := by rw [turn b a]; exact Nat.pos_of_ne_zero zero
    have cut : length b + length (b*a) ≤ length (b⁻¹*(b*a)) := by
      rw [inv_mul_cancel_left, turn b a]
      exact second
    exact shorten turn p.swap.cut hb pos (.inr cut)
  exact ⟨a, b, p, ⟨ha, hb, .inr ⟨Nat.lt_of_not_ge first, Nat.lt_of_not_ge second⟩⟩, mark⟩
termination_by length a + length b
decreasing_by
  · omega
  · rw [turn b a]
    omega

/-- Either the original monoid has a mixed word of compact powers,
or a positive basis reaches strict short overlap. Only the original
basis can stop with a short inverse product. -/
theorem descent (turn : ∀ a b, length (a*b) = length (b*a))
    (hx : 0 < length x) (hy : 0 < length y) :
    (∃ w, false ∈ w ∧ true ∈ w ∧ length (spell x y w) = 0) ∨
    ∃ a b, Basis x y a b ∧ 0 < length a ∧ 0 < length b ∧
      length b < length a + length (a*b) ∧ length a < length b + length (a*b) ∧
      ((a = x ∧ b = y) ∨ length a + length b ≤ length (a⁻¹*b)) := by
  obtain ⟨a, b, p, ⟨ha, hb, win | strict⟩, mark⟩ :=
    shorten length turn .letters hx hy (.inl ⟨rfl, rfl⟩)
  · obtain ⟨w, eq, h₀, h₁⟩ := p.mixed
    exact .inl ⟨w, h₀, h₁, eq.symm ▸ win⟩
  · exact .inr ⟨a, b, p, ha, hb, strict.1, strict.2, mark⟩

end MatrixMortality.PrimeDescent
