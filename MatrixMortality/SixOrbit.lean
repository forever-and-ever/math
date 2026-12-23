import MatrixMortality.DyadicOrbit

/-!
# All denominators supported on two and three

Stretch the negative half letter by preceding it with k inverse
tripling steps. Positive words can undo this change by spelling
the forward steps first. The inverse of the stretched letter clears
an additional factor of three from the target.
-/

namespace MatrixMortality.NegativeHalf

open DigitLift

/-- Only powers of two and three are needed in a denominator. -/
def Six (z : ℚ) : Prop := ∃ n : ℕ, Dyadic ((3:ℚ)^n*z)

/-- Precede negative halving in the new coordinate by k inverse steps. -/
def stretch : ℕ → ℚ → ℚ
  | 0, x => move false x
  | k+1, x => stretch k ((x-1)/3)

/-- The inverse of the stretched letter. -/
def back : ℕ → ℚ → ℚ
  | 0, x => -2*x-1
  | k+1, x => 3*back k x+1

/-- Full two-letter orbit starting at zero, with arbitrary order. -/
inductive FromZero (k : ℕ) : ℚ → Prop
  | start : FromZero k 0
  | grow {x} : FromZero k x → FromZero k (3*x+1)
  | cut {x} : FromZero k x → FromZero k (stretch k x)

variable {x : ℚ} {k n : ℕ}

private theorem undo (k : ℕ) (x : ℚ) : stretch k (back k x) = x := by
  induction k with
  | zero => simp [stretch, back, move]
  | succ k ih => rw [back, stretch, show (3*back k x+1-1)/3 = back k x by ring, ih]

private theorem prepare (k : ℕ) (x : ℚ) : ∃ z, FromZero k x → FromZero k z ∧
    stretch k z = move false x := by
  suffices ∀ m : ℕ, ∃ z, FromZero k x → FromZero k z ∧ stretch m z = move false x from this k
  intro m
  induction m with
  | zero => exact ⟨x, fun h => ⟨h, rfl⟩⟩
  | succ m ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨3*z+1, fun h => ⟨(hz h).1.grow, ?_⟩⟩
    rw [stretch, show (3*z+1-1)/3 = z by ring, (hz h).2]

private theorem contains (h : Dyadic x) (k : ℕ) : FromZero k x := by
  obtain ⟨w, rfl⟩ := dyadic.mpr h
  clear h
  induction w with
  | nil => exact .start
  | cons b w ih =>
    cases b with
    | true => exact ih.grow
    | false =>
      obtain ⟨z, hw⟩ := prepare k (point w)
      change FromZero k (move false (point w))
      rw [← (hw ih).2]
      exact (hw ih).1.cut

private theorem integral {a b : ℤ} (h : Dyadic x) : Dyadic (a*x+b) := by
  obtain ⟨m, c, eq⟩ := h
  refine ⟨m, a*c+2^m*b, ?_⟩
  push_cast
  rw [← eq]
  ring

private theorem clearThree (h : Dyadic ((3:ℚ)^(n+1)*x)) :
    Dyadic ((3:ℚ)^n*back (k+1) x) := by
  induction k with
  | zero =>
    convert integral (a := -2) (b := (-2)*3^n) h using 1
    simp only [back, pow_succ]
    push_cast
    ring
  | succ k ih =>
    convert integral (a := 3) (b := 3^n) ih using 1
    rw [back]
    push_cast
    ring

private theorem keep (h : Six x) (a b : ℤ) : Six (a*x+b) := by
  obtain ⟨n, h⟩ := h
  refine ⟨n, ?_⟩
  convert integral (a := a) (b := 3^n*b) h using 1
  push_cast
  ring

private theorem allowed (h : Six x) (k : ℕ) : Six (stretch k x) := by
  induction k generalizing x with
  | zero =>
    obtain ⟨n, m, a, eq⟩ := h
    refine ⟨n, m+1, -a-2^m*3^n, ?_⟩
    rw [stretch, move, pow_succ]
    push_cast
    rw [← eq]
    ring
  | succ k ih =>
    rw [stretch]
    apply ih
    have lower : Six (x-1) := by simpa [sub_eq_add_neg] using keep h 1 (-1)
    obtain ⟨n, hn⟩ := lower
    exact ⟨n+1, by rw [show (3:ℚ)^(n+1)*((x-1)/3) = 3^n*(x-1) by ring]; exact hn⟩

/-- As soon as at least one tripling has been removed from the second letter,
all and only rationals with denominators supported on two and three occur. -/
theorem six_orbit (k : ℕ) : FromZero (k+1) x ↔ Six x := by
  constructor
  · intro path
    induction path with
    | start => exact ⟨0, 0, 0, by norm_num⟩
    | grow _ ih => simpa using keep ih 3 1
    | cut _ ih => exact allowed ih _
  · rintro ⟨n, h⟩
    induction n generalizing x with
    | zero => exact contains (by simpa using h) _
    | succ n ih =>
      have ready := (ih (clearThree (k := k) h)).cut
      rwa [undo] at ready

end MatrixMortality.NegativeHalf
