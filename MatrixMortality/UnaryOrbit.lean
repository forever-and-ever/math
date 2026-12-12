import MatrixMortality.TerminalTile

/-!
# Unary waits and commits

One control counts. A commit reads the count and resets it. No word
condition is imposed: a final unfinished wait is part of the state.
-/

namespace MatrixMortality.Unary
open scoped Matrix

/-- Reachability by any control word, including the empty word. -/
def Orbit {α : Type*} {n : ℕ} (m : α → Square (Fin n) ℚ)
    (u v : Fin n → ℚ) : Prop := ∃ word : List α, wordProduct m word *ᵥ u = v

theorem Orbit.start {α : Type*} {n : ℕ} (m : α → Square (Fin n) ℚ) (u : Fin n → ℚ) :
    Orbit m u u := ⟨[], by simp⟩

theorem Orbit.step {α : Type*} {n : ℕ} {m : α → Square (Fin n) ℚ}
    {u v : Fin n → ℚ} (path : Orbit m u v) (a : α) : Orbit m u (m a *ᵥ v) := by
  obtain ⟨word, hw⟩ := path
  exact ⟨a :: word, by rw [wordProduct_cons, ← Matrix.mulVec_mulVec, hw]⟩

/-- A two-operation register that counts unary pulses and commits the completed digit. -/
theorem orbit_counter {α : Type*} {n : ℕ} (m : α → Square (Fin n) ℚ)
    (v : List ℕ → ℕ → Fin n → ℚ) (pulse : α) (commit : ℕ → α)
    (tick : ∀ g t, m pulse *ᵥ v g t = v g (t+1))
    (waits : ℕ → ℕ)
    (push : ∀ g x, m (commit x) *ᵥ v g (waits x) = v (g ++ [x]) 0) (g : List ℕ) :
    Orbit m (v [] 0) (v g 0) := by
  induction g using List.reverseRecOn with
  | nil => exact Orbit.start _ _
  | append_singleton gs x ih =>
    have run (t : ℕ) : Orbit m (v [] 0) (v gs t) := by
      induction t with
      | zero => exact ih
      | succ t prev => simpa only [tick] using prev.step pulse
    simpa only [push] using (run (waits x)).step (commit x)

theorem sound_orbit {α : Type*} {n : ℕ} (m : α → Square (Fin n) ℚ)
    (v : List ℕ → ℕ → Fin n → ℚ)
    (closed : ∀ a g t, ∃ g' t', m a *ᵥ v g t = v g' t') (word : List α) :
    ∃ g t, wordProduct m word *ᵥ v [] 0 = v g t := by
  induction word with
  | nil => exact ⟨[], 0, by simp⟩
  | cons a w ih =>
    obtain ⟨g, t, reached⟩ := ih
    obtain ⟨g', t', next⟩ := closed a g t
    exact ⟨g', t', by rw [wordProduct_cons, ← Matrix.mulVec_mulVec, reached, next]⟩

/-- The binary controls reach precisely all completed waits with any trailing count. -/
theorem binary_orbit {n : ℕ} (m : Bool → Square (Fin n) ℚ)
    (v : List ℕ → ℕ → Fin n → ℚ)
    (tick : ∀ g t, m false *ᵥ v g t = v g (t+1))
    (push : ∀ g t, m true *ᵥ v g t = v (g ++ [t]) 0)
    (p : (Fin n → ℚ) → Prop) :
    (∃ word, p (wordProduct m word *ᵥ v [] 0)) ↔ ∃ g t, p (v g t) := by
  constructor
  · rintro ⟨w,hit⟩
    obtain ⟨g,t,h⟩ := sound_orbit m v (fun a g t => by
      cases a with
      | false => exact ⟨_,_,tick g t⟩
      | true => exact ⟨_,_,push g t⟩) w
    exact ⟨g,t,h ▸ hit⟩
  · rintro ⟨g,t,hit⟩
    have run (k : ℕ) : Orbit m (v [] 0) (v g k) := by
      induction k with
      | zero => exact orbit_counter m v false (fun _ => true) tick id push g
      | succ k ih => simpa only [tick] using ih.step false
    obtain ⟨w,h⟩ := run t
    exact ⟨w,by rwa [h]⟩

/-- Split off the leftmost letter to exclude the empty product, even when
the initial state itself passes the test. -/
theorem positive_orbit {n : ℕ} (m : Bool → Square (Fin n) ℚ)
    (v : List ℕ → ℕ → Fin n → ℚ)
    (tick : ∀ g t, m false *ᵥ v g t = v g (t+1))
    (push : ∀ g t, m true *ᵥ v g t = v (g ++ [t]) 0)
    (p : (Fin n → ℚ) → Prop) :
    (∃ word, word ≠ [] ∧ p (wordProduct m word *ᵥ v [] 0)) ↔
      ∃ g t, (g≠[] ∨ t≠0) ∧ p (v g t) := by
  have tail (a : Bool) :
      (∃ w, p (wordProduct m (a::w) *ᵥ v [] 0)) ↔ ∃ g t, p (m a *ᵥ v g t) := by
    simp only [wordProduct_cons,← Matrix.mulVec_mulVec]
    exact binary_orbit m v tick push (fun x => p (m a *ᵥ x))
  constructor
  · rintro ⟨w,live,hit⟩
    obtain ⟨a,w,rfl⟩ := List.exists_cons_of_ne_nil live
    obtain ⟨g,t,endAt⟩ := (tail a).mp ⟨w,hit⟩
    cases a with
    | false => exact ⟨g,t+1,.inr (by omega),tick g t ▸ endAt⟩
    | true => exact ⟨g++[t],0,.inl (by simp),push g t ▸ endAt⟩
  · rintro ⟨g,t,live,hit⟩
    suffices ∃ a w, p (wordProduct m (a::w) *ᵥ v [] 0) by
      obtain ⟨a,w,h⟩ := this
      exact ⟨a::w,by simp,h⟩
    cases t with
    | succ t => exact ⟨false,(tail false).mpr ⟨g,t,by rw [tick]; exact hit⟩⟩
    | zero =>
      cases g using List.reverseRecOn with
      | nil => simp at live
      | append_singleton w x => exact ⟨true,(tail true).mpr ⟨w,x,by rw [push]; exact hit⟩⟩

end MatrixMortality.Unary
