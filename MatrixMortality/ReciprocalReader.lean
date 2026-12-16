import MatrixMortality.ReciprocalWindow

/-!
# Checking guessed neighbours by multiplication

Neither the start of the tiles nor the two vertical exponents are assumed
synchronized. The terminal tile cannot be claimed without a neighbour.
-/

namespace MatrixMortality.Reciprocal

namespace Mask

variable (s : Mask)

theorem early_act {i : ℕ} (lt : i < s.a) (f : Tape) : s.act f i = f i := by
  have := s.an
  have := s.nu
  simp only [act, Pi.sub_apply, Pi.add_apply, delay, if_neg lt.not_ge,
    if_neg (show ¬s.n ≤ i by omega), if_neg (show ¬s.u ≤ i by omega), sub_zero, add_zero]

private theorem lock {r l : ℕ} {f g : Tape} (start : f 0 ≠ 0) (first : g 0 ≠ 0)
    (visible : r < l) (eq : ∀ i < l, s.act (s.act (delay r f)) i = delay s.m g i) :
    r = s.m := by
  have low := eq r visible
  rw [s.commute, s.commute, delay, if_pos le_rfl, Nat.sub_self,
    s.early_act s.pos, s.early_act s.pos, delay] at low
  have le : s.m ≤ r := by
    by_contra bad
    rw [if_neg bad] at low
    exact start low
  by_contra bad
  have high := eq s.m (by omega)
  rw [s.commute, s.commute, delay, if_neg (show ¬r ≤ s.m by omega),
    delay, if_pos le_rfl, Nat.sub_self] at high
  exact first high.symm

theorem field {p : ℕ} (f g : Tape) :
    (∀ i < s.m + p, s.act (s.act (delay s.m f)) i = delay s.m g i) ↔
      (∀ t < p, s.act (s.act f) t = g t) := by
  rw [s.commute, s.commute]
  constructor
  · intro eq t lt
    simpa [delay] using eq (s.m+t) (by omega)
  · intro eq i lt
    simp only [delay]
    split
    next _ => exact eq _ (by omega)
    next _ => rfl

/-- Digits on the two independent tracks of the inverse. -/
def strip (D : ℤ) (r : ℕ) (tiles : ℕ → ℕ) (h : Tape) := D • delay r (paint tiles) - h

/-- The proposed local windows. Unused positions may be empty windows. -/
def guesses (D : ℤ) (w : ℕ → Window) : Tape := D • (fun t => (w t).value)

variable {D B F Z : ℤ} {p r : ℕ} {tiles : ℕ → ℕ} {w : ℕ → Window} {h : Tape}

/-- All horizontal tests and the choice of permitted windows are external
to this theorem. The congruence forces every guessed window to be the
actual one, including absences at the beginning of the stream. -/
theorem reader (a : s.a%11 = 1) (n : s.n%11 = 3) (big : 20 < D)
    (start : tiles 0 ≠ 0) (first : (w 0).value ≠ 0)
    (endmark : ∃ t < p, (w t).value ≠ code (tiles t))
    (ok : Painted tiles) (valid : ∀ t < p, Window.coloured t (w t))
    (bit : Bit (r+p) h)
    (data : Trace B (r+p) Z (strip D r tiles h))
    (ref : Trace B (r+p) F (guesses D w))
    (size : Budget B (r+p) (strip D r tiles h) (guesses D w)) :
    B^(r+p) ∣ (s.value B + B^s.m*F)*Z+1 ↔
      r = s.m ∧ p ≤ s.m ∧ s.a ∣ s.n ∧ s.u = s.n + s.a ∧
      (∀ i < r+p, s.act h i = head i) ∧ (∀ t < p, w t = s.view tiles t) := by
  rw [s.gate data ref size, strip, guesses, s.tracks big bit]
  constructor
  · rintro ⟨stop, clock, stencil⟩
    obtain ⟨t, lt, marker⟩ := endmark
    have live : paint tiles 0 ≠ 0 := by simp [paint, code, start]
    have aligned := s.lock live first (by omega) stencil
    subst r
    have table := (s.field _ _).mp stencil
    have wide : s.a ≤ t := by
      by_contra! short
      have eq := table t lt
      rw [s.early_act short, s.early_act short] at eq
      exact marker eq.symm
    have := s.nu
    have := s.um
    obtain ⟨div, join⟩ := s.spacing (by omega) bit clock
    refine ⟨rfl, by omega, div, join, clock, fun j hj => ?_⟩
    exact Window.unique (valid _ hj) (s.colour a n ok j)
      ((table j hj).symm.trans (s.stamp join tiles j))
  · rintro ⟨rfl, room, _, join, clock, eq⟩
    refine ⟨by omega, clock, (s.field _ _).mpr (fun t lt => ?_)⟩
    rw [s.stamp join, eq t lt]

end Mask

end MatrixMortality.Reciprocal
