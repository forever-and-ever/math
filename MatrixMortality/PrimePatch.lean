import Mathlib.Data.Nat.Basic

/-!
# The finite graph after two changes of letter

The relation at n uses n copies of Y, allowing a compact group of
choices between and outside them. There need not be an exact graph
on residue classes for zero or one copy.
-/

namespace MatrixMortality.PrimePatch

variable {α β : Type*}

/-- A relation at each length, with composition at arbitrary cuts.
Two copies allow either endpoint to move within its box. -/
structure Cover (key : α → β) (r : ℕ → α → α → Prop) : Prop where
  cut : ∀ (m n : ℕ) (x y : α), r (m+n) x y ↔ ∃ z, r m x z ∧ r n z y
  spread : ∀ {x y u v}, r 2 x y → key x = key u → key y = key v → r 2 u v

/-- Existential projection of one relation to boxes. -/
def arc (key : α → β) (r : α → α → Prop) (i j : β) : Prop :=
  ∃ x y, key x = i ∧ key y = j ∧ r x y

/-- The first edge uses two copies; all subsequent edges use one. -/
def walk (key : α → β) (r : ℕ → α → α → Prop) : ℕ → β → β → Prop
  | 0 => arc key (r 2)
  | n+1 => fun i j => ∃ k, walk key r n i k ∧ arc key (r 1) k j

namespace Cover

variable {key : α → β} {r : ℕ → α → α → Prop} (s : Cover key r)

include s

/-- Saturation of a short prefix and suffix suffices, even if they overlap. -/
theorem lift {n : ℕ} {x y u v : α} (hit : r (n+2) x y)
    (start : key x = key u) (goal : key y = key v) : r (n+2) u v := by
  have move : r (2+n) u y := by
    obtain ⟨z, left, right⟩ := (s.cut 2 n x y).mp (Nat.add_comm n 2 ▸ hit)
    exact (s.cut 2 n u y).mpr ⟨z, s.spread left start rfl, right⟩
  obtain ⟨z, left, right⟩ := (s.cut n 2 u y).mp (Nat.add_comm 2 n ▸ move)
  exact (s.cut n 2 u v).mpr ⟨z, left, s.spread right rfl goal⟩

/-- The same finite graph works at all lengths and all pairs of endpoints. -/
theorem exact_walk (n : ℕ) (x y : α) :
    r (n+2) x y ↔ walk key r n (key x) (key y) := by
  induction n generalizing y with
  | zero =>
    constructor
    · exact fun hit => ⟨x, y, rfl, rfl, hit⟩
    · rintro ⟨u, v, start, goal, hit⟩
      exact s.spread hit start goal
  | succ n ih =>
    rw [walk]
    constructor
    · intro hit
      obtain ⟨z, left, right⟩ := (s.cut (n+2) 1 x y).mp hit
      exact ⟨key z, (ih z).mp left, z, y, rfl, rfl, right⟩
    · rintro ⟨k, path, u, v, mid, goal, edge⟩
      have head := (ih u).mpr (mid.symm ▸ path)
      have join := (s.cut (n+2) 1 x v).mpr ⟨u, head, edge⟩
      exact s.lift (n := n+1) join rfl goal

end Cover

/-- If each compact move fixes its input then the two intervening
steps give three consecutive visits to the fixed set. -/
theorem variation (fixed : α → Prop) (y f g : α → α)
    (stop : ∀ x, fixed x → fixed (y x) → fixed (y (y x)) → False)
    (hf : ∀ x, fixed x → f x = x) (hg : ∀ x, fixed x → g x = x)
    (x : α) : ¬fixed x ∨ ¬fixed (y (f x)) ∨ ¬fixed (y (g (y (f x)))) := by
  by_cases start : fixed x
  · rw [hf x start]
    by_cases mid : fixed (y x)
    · rw [hg _ mid]
      exact .inr (.inr (stop x start mid))
    · exact .inr (.inl mid)
  · exact .inl start

end MatrixMortality.PrimePatch
