import Planar.Pipe

/-!
# Parsing unrestricted products

Each local rule has two obligations. Soundness must not increase the budget
of expanded steps, so it can be used under induction on the budget. Completeness only
needs to supply some word; a scan may take arbitrarily many letters.
-/

namespace Planar.Sieve

/-- A continuation, with separate unbounded and bounded witness predicates. -/
structure Flow where
  /-- Some word succeeds. -/
  succeeds : Prop
  /-- A word succeeds within the indicated step budget. -/
  within : Nat → Prop

namespace Flow

/-- Replacing a prefix by its exits never lengthens the remaining word.
Every success from an exit can conversely be prefixed. -/
def Routes (a b : Flow) : Prop :=
  (∀ n, a.within n → b.within n) ∧ (b.succeeds → a.succeeds)

/-- Direction of sound decoding, from a prefix to its possible continuations. -/
infix:50 " ⤳ " => Routes

variable {a b c : Flow}

theorem refl (a : Flow) : a ⤳ a := ⟨fun _ h => h, id⟩

theorem Routes.thenDo (f : a ⤳ b) (g : b ⤳ c) : a ⤳ c :=
  ⟨fun n h => g.1 n (f.1 n h), fun h => f.2 (g.2 h)⟩

instance : Trans Routes Routes Routes := ⟨Routes.thenDo⟩

/-- No continuation. -/
def dead : Flow := ⟨False, fun _ => False⟩

/-- Either continuation is available. -/
def fork (a b : Flow) : Flow := ⟨a.succeeds ∨ b.succeeds, fun n => a.within n ∨ b.within n⟩

/-- Grant a continuation only if the guard holds. -/
def check (p : Prop) (a : Flow) : Flow := ⟨p ∧ a.succeeds, fun n => p ∧ a.within n⟩

theorem failed {p : Prop} (h : ¬p) (a : Flow) : check p a = dead := by
  simp [check, dead, h]

theorem passed {p : Prop} (h : p) (a : Flow) : check p a = a := by
  simp [check, h]

end Flow
end Planar.Sieve
