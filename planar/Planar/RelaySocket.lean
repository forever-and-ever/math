import Planar.RelayChase

/-!
# Every combination of switches

An exhibition gives settled readings at one and the same input.
Every socket must allow both settings without changing the prefix
on its left. Linear tests are checked on the settled rows. Equality
of the two apertures at a switch follows by cancellation, not by an
assumption about the time of the next check.
-/

namespace Planar.Relay
open MatrixMortality ReturnHinge Beam Window

/-- The window of an optional activation. -/
def switch (k : ℕ) (b : Bool) : Window := (.button b,k)

/-- An indexed collection of provisional readings. Rows need not
pass the checks, but a passing row must lead to a verified leaf. -/
structure Exhibition (m : Rig) (leave gate : Beam → Prop) (start : Beam)
    (size : ℕ) (row : List Window → Beam → Prop) : Prop where
  space : Room m
  count : ∀ l x, row l x → l.length = size
  room : ∀ l x, row l x → Window.Bounded m l x
  exactAt : ∀ l x, row l x → Window.roll m l x = start
  both : ∀ h k b t x, row (h++switch k b::t) x → ∀ c, ∃ s y, row (h++switch k c::s) y
  done : ∀ l x, row l x → Window.Pass l → Panel m leave gate false x

namespace Exhibition

variable {m : Rig} {leave gate : Beam → Prop} {start x : Beam} {size k : ℕ}
  {row : List Window → Beam → Prop} {h l t : List Window} {b : Bool} {strict : Bool}

private theorem fork (openAt : Window.Bounded m (switch k false::l) x)
    (space : Room m) {y : Beam}
    (same : roll m (switch k false::l) x = roll m (switch k true::t) y)
    (dark : Panel m leave gate false (spacer m k (roll m l x)))
    (fire : Panel m leave gate false (spacer m k (roll m t y))) :
    Panel m leave gate strict (roll m (switch k false::l) x) := by
  have eq := prepend_injective m socket (a₁ := spacer m k (roll m l x))
    (a₂ := undo m true (spacer m k (roll m t y))) same
  refine .choose (openAt.back space) dark ?_
  change Panel m leave gate false ((spacer m k (roll m l x)).add m.ink)
  rw [eq,undo_true]
  exact fire

variable (e : Exhibition m leave gate start size row)
include e

theorem cancel {y : Beam} (left : row (h++l) x) (right : row (h++t) y) :
    roll m l x = roll m t y := by
  have same := (e.exactAt _ _ left).trans (e.exactAt _ _ right).symm
  rw [roll_append,roll_append] at same
  exact roll_injective m h same

private theorem scan (n : ℕ) (ok : row (h++l) x) (prev : Window.Pass h)
    (len : l.length = n) (move : strict = true → l ≠ []) :
    Panel m leave gate strict (roll m l x) := by
  induction n generalizing h l x strict with
  | zero =>
    have nil := List.length_eq_zero_iff.mp len
    subst l
    rw [List.append_nil] at ok
    have clear : strict = false := by
      cases strict with
      | true => exact (move rfl rfl).elim
      | false => rfl
    rw [clear]
    exact e.done h x ok prev
  | succ n ih =>
    obtain ⟨w,t,rfl⟩ := List.exists_cons_of_ne_nil
      (show l ≠ [] from fun he => by simp [he] at len)
    have back := (e.room _ _ ok).suffix
    have advance {i : Window} {s : List Window} {y : Beam}
        (step : row (h++i::s) y) (pass : i.1.Pass) :
        Panel m leave gate false (roll m s y) := by
      have length : s.length = n := by
        have count := (e.count _ _ ok).trans (e.count _ _ step).symm
        simp only [List.length_append,List.length_cons] at count len
        omega
      have good : Window.Pass [i] := by simpa [Window.Pass] using pass
      have placed : row ((h++[i])++s) y := by simpa using step
      exact ih placed (prev.join good) length (by simp)
    by_cases button : ∃ c, w.1 = Atom.button c
    · obtain ⟨c,hc⟩ := button
      obtain ⟨a,k⟩ := w
      change a = Atom.button c at hc
      subst a
      obtain ⟨l₀,x₀,off⟩ := e.both h k c t x ok false
      obtain ⟨l₁,x₁,on⟩ := e.both h k c t x ok true
      have dark := (e.room _ _ off).suffix
      have live := (e.room _ _ on).suffix
      rw [e.cancel ok off]
      exact fork dark e.space (e.cancel off on) (dark.spacer e.space (advance off trivial))
        (live.spacer e.space (advance on trivial))
    · exact back.forced e.space (not_exists.mp button) (advance ok)

/-- A single nonempty row and the finite checks on its alternatives
certify a strictly advancing comparison. -/
theorem panel (ok : row l x) (pos : l ≠ []) : Panel m leave gate true start := by
  rw [← e.exactAt _ _ ok]
  exact e.scan l.length (h := []) ok (by simp [Window.Pass]) rfl (fun _ => pos)

end Exhibition
end Planar.Relay
