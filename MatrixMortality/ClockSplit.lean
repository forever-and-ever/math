import MatrixMortality.ClockAfter

/-!
# Reciprocal gaps

After removing the common prefix of two different addresses, their
distance is a monomial times a gap across the two first-level intervals.
At either sign and every pair of positive depths, no binary word can
read the reciprocal of such a gap, even with a four-digit perturbation.
-/

namespace MatrixMortality.Crossed

open Place

variable {t x y h : ℚ} {b : Bool} {n i j : ℕ} {w : List Bool}

theorem Painted.dry (a : Painted t) (n : ℕ) : Dry n t := by
  obtain ⟨x,y,c,hx,hy,e,d⟩ := a.digits
  refine ⟨x,y,hx,hy,?_⟩
  cases c
  · have he : east.key^2 ∣ x-1 := e
    have hd := Trace.first d
    exact ⟨.inr ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans he),.inl hd,fun _ => .inr ⟨hd,he⟩⟩
  · have hd : west.key^2 ∣ y-1 := d
    exact ⟨.inl e.first,.inr ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd),
      fun _ => .inl ⟨e.first,hd⟩⟩

/-- Exclusion in the two depth coordinates, with no restriction on the word. -/
theorem no_split (a : Painted t) (d : Painted x) (e : Painted y) (u : Tint h)
    (cost : i+j = 3*n+2) :
    ¬Reads rate w (address rate t ((ash x-birch y)*h) b n i) := by
  intro hit
  have ht := a.range
  exact Return.impossible ⟨by constructor <;> linarith,Mark.split_gap d e u _,cost,hit⟩
    (.inl (a.dry n))

end MatrixMortality.Crossed
