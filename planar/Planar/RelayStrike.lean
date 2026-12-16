import Planar.RelayWord

/-! # Projective incidence for the two fixed generators -/

namespace Planar.Relay
open Shuttle Mortality

variable {p : Base} {g : Scale} {i j : Rail g} {s : Bool} {u w : List Bool}
  {v : List Stroke} {n : Nat}

/-- A signed path has the same action as its score up to a known power
of p. This exponent need not be computed from the input. -/
def Covers (p : Base) (s : Bool) (w : List Bool) (v : List Stroke) (n : Nat) :=
  ∀ k, p.run w (-(p.height k : Rat), 1) =
    p.shrink n (signed s (render (Stroke.act p.clock) v (terminal p.clock k)))

theorem Covers.done (p : Base) : Covers p false p.shear [] 0 := by
  intro k
  rw [p.lower, p.height_cast]
  simp [Base.shrink, terminal, render, signed, Clock.echo]

theorem Covers.step {a : Stroke} (h : Covers p (across s a) w v n) :
    Covers p s (p.token s a ++ w) (a :: v) (n+weight a) := by
  intro k
  rw [p.join, h k, p.scales, p.cover, p.shrink_add, render_cons]

theorem Thread.decode (thread : Thread p g i s w) :
    ∃ v n, Walk (Hop g) i v (bottom g) ∧ Covers p s w v n := by
  induction thread with
  | done => exact ⟨_, _, .nil _, Covers.done p⟩
  | step edge _ ih =>
    obtain ⟨_, _, path, cover⟩ := ih
    exact ⟨_, _, .step edge path, cover.step⟩

theorem Walk.encode (p : Base) (path : Walk (Hop g) i v j) (endAt : j = bottom g) :
    ∃ s w n, Thread p g i s w ∧ Covers p s w v n := by
  induction path with
  | nil =>
    rw [endAt]
    exact ⟨_, _, _, .done, Covers.done p⟩
  | @step x a y v z edge _ ih =>
    obtain ⟨t, w, n, thread, cover⟩ := ih endAt
    let s := across t a
    have same : t = across s a := by cases a <;> simp [s, across]
    have tail : Thread p g y (across s a) w := same ▸ thread
    have spec : Covers p (across s a) w v n := same ▸ cover
    exact ⟨s, _, _, .step edge tail, spec.step⟩

theorem Base.shrunk (p : Base) (x y : Rat) :
    p.run p.squeeze (x,y) = (x/p.q, p.q*y) := by
  rw [squeeze, join, quarter, rotate, neg_mul, neg_neg]

theorem Fringe.zero (h : Fringe p u) (z : Column) : (p.run u z).1 = 0 ↔ z.1 = 0 := by
  induction h with
  | nil => rfl
  | @step a w _ ih =>
    rw [p.join, ← ih]
    generalize p.run w z = b
    obtain ⟨x,y⟩ := b
    cases a with
    | lower => rw [Base.pad, p.lower]
    | raise => rw [Base.pad, p.raise]
    | stretch => rw [Base.pad, p.diagonal]; simp [p.nz]
    | squeeze => rw [Base.pad, p.shrunk]; simp [p.nz]

theorem Base.origin_hit (p : Base) (g : Scale) (s : Bool) (v : Column) (n : Nat) :
    (p.run (p.origin g s) (p.shrink n (signed s v))).1 = 0 ↔
      v.1 = -p.clock.Z^(seed g)*v.2 := by
  obtain ⟨x,y⟩ := v
  rw [origin, join, full, scales]
  have ne := pow_ne_zero n p.nz
  cases s with
  | false =>
    simp only [signed, Bool.false_eq_true, if_false, translate, shrink, height_cast,
      div_eq_zero_iff, ne, or_false]
    constructor <;> intro h <;> linear_combination h
  | true =>
    simp only [signed, if_true, retreat, shrink, height_cast, div_eq_zero_iff, ne, or_false]
    constructor <;> intro h <;> linear_combination -h

theorem Base.origin_at (p : Base) (g : Scale) (s : Bool) (n : Nat) :
    p.run (p.origin g s) (p.shrink n (signed s (-p.clock.Z^(seed g), 1))) =
      (0, 1/p.q^n) := by
  rw [origin, join, full, scales]
  rw [← p.height_cast]
  generalize p.height (seed g) = k
  cases s <;> simp [signed, translate, retreat, shrink]

/-- Positive integer passed to the two-generator query. -/
def query (g : Scale) (p : Base) (m : Nat) := p.height (g.addr (g.input m))

/-- The exact launch column fixes the scale of an accepting product. -/
theorem victory (g : Scale) (p : Base) (m : Nat) (halt : SourceMachine.U2Halts m) :
    ∃ w ∈ script p g, ∃ n, p.run w (-(query g p m : Rat), 1) = (0, 1/p.q^n) := by
  obtain ⟨_, run⟩ := sing g p.clock m halt
  obtain ⟨v, path, line⟩ := run.expand trivial
  obtain ⟨s, w, n, thread, covers⟩ := path.encode p rfl
  refine ⟨p.origin g s ++ w, ⟨[], s, w, .nil, thread, rfl⟩, n, ?_⟩
  rw [query, p.join, covers, line, p.origin_at]

/-- Even a zero first coordinate, for any word in the fixed language,
forces the computation to halt. -/
theorem incidence (g : Scale) (p : Base) (m : Nat) :
    (∃ w ∈ script p g, (p.run w (-(query g p m : Rat), 1)).1 = 0) ↔
      SourceMachine.U2Halts m := by
  constructor
  · rintro ⟨_, ⟨u, s, w, left, thread, rfl⟩, hit⟩
    obtain ⟨v, n, path, proof⟩ := thread.decode
    rw [p.join, left.zero, p.join, query, proof, p.origin_hit] at hit
    exact (controlled g p.clock m).mp ⟨v, path, hit⟩
  · intro halt
    obtain ⟨w, accepted, n, hit⟩ := victory g p m halt
    exact ⟨w, accepted, by rw [hit]⟩

end Planar.Relay
