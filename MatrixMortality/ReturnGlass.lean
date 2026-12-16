import MatrixMortality.ReturnQuota

/-!
# Fourteen low places of the circuit parameters

The following three Taylor remainders are bounded before the choice
of radix. They suffice for both the misplaced and aligned gates.
-/

namespace MatrixMortality.ReturnHinge

open ReturnSpelling

/-- Taylor data in the digit chart. -/
structure Slopes {q : ℚ} (g : Dial q) (s : Place q) (T : ℕ) : Prop where
  /-- Y starts with the digit string 0, 1. -/
  base : ∃ y ∈ s.ring, |y| ≤ T ∧ g.base = q^7+q^14*y
  /-- K starts with 1, 0. -/
  gain : ∃ y ∈ s.ring, |y| ≤ T ∧ g.gain = 1+q^14*y
  /-- The endpoint parameter starts with minus one. -/
  edge : ∃ y ∈ s.ring, |y| ≤ T ∧ g.edge = -1+q^14*y

/-- Size budget for leaves of the preimage calculations. -/
def stock (T D : ℕ) := initial T D + reel T 8 + 3*T + D

/-- All low precision data of the reader. -/
structure Glass {q : ℚ} (g : Dial q) (s : Place q) (T D : ℕ) : Prop where
  /-- Bounds of the assembled device. -/
  fit : g.Fit s
  /-- Programmable mask bound. -/
  tape : Tape g s T
  /-- Taylor conditions at the start. -/
  slopes : Slopes g s T
  /-- The first digit comparison separates all possible constants. -/
  clear : Clear s (4*(D+10))


/-- A list read as coefficients in order of ascending powers. -/
def row (ds : List ℤ) : Jet := fun i => ds[i]?.getD 0

/-- A remainder starting at n can be inserted without changing a lower coefficient. -/
theorem Film.plus_tail {q x y : ℚ} {s : Place q} {n B C : ℕ} {p : Jet}
    (a : Film s B n x p) (mem : y ∈ s.ring) (bound : |y| ≤ C) :
    Film s (B+C) n (x+q^n*y) p := by
  have empty := Film.endAt (s := s) (fun _ => 0) mem bound
  exact (a.add (empty.push n)).change (fun i _ => by simp [delay])

namespace Glass

variable {q x y : ℚ} {s : Place q} {g : Dial q} {T D : ℕ}

theorem zero (a : Glass g s T D) : Pane s (stock T D) 0 37 g.zero origin :=
  .start (a.tape.zero a.fit) (by unfold stock initial; omega)

theorem data (a : Glass g s T D) {ds : List ℤ} (b : Bounded s D ds y)
    (len : ds.length = 5) :
    Pane s (stock T D) 0 37 (g.data (pack q ds y)) (paint 6 origin ds) :=
  .start (a.tape.data a.fit b len) (by unfold stock; omega)

theorem power (a : Glass g s T D) (e : ℤ) (bound : e.natAbs ≤ 8) :
    Pane s (stock T D) 0 37 (g.v^e) (ReturnSpelling.power e) :=
  .start (a.tape.power_film a.fit bound) (by unfold stock; omega)

theorem base (a : Glass g s T D) :
    Pane s (stock T D) 0 14 g.base (row [0,0,0,0,0,0,0,1]) := by
  obtain ⟨y,hy,by',eq⟩ := a.slopes.base
  have term := (Film.const (s := s) 1 7).push 7
  rw [Int.cast_one,mul_one] at term
  rw [eq]
  refine (Pane.start (term.plus_tail hy by') ?_).change ?_
  · unfold stock
    change 1+T ≤ _
    omega
  · decide

theorem gain (a : Glass g s T D) :
    Pane s (stock T D) 0 14 g.gain (row [1]) := by
  obtain ⟨y,hy,by',eq⟩ := a.slopes.gain
  have term := Film.const (s := s) 1 14
  rw [Int.cast_one] at term
  rw [eq]
  refine (Pane.start (term.plus_tail hy by') ?_).change ?_
  · unfold stock
    change 1+T ≤ _
    omega
  · decide

theorem offset (a : Glass g s T D) :
    Pane s (stock T D) 0 14 g.device.delta (row []) := by
  obtain ⟨y,hy,by',eq⟩ := a.slopes.edge
  have inv := a.fit.tuned.edgeInv.integral
  have mem := s.ring.mul_mem hy (s.ring.sub_mem s.ring.one_mem inv)
  have size : |y*(1-g.device.a⁻¹)| ≤ ((3*T:ℕ):ℚ) := by
    exact (Cap.mul by' (Cap.one.sub a.fit.narrow.right)).relax (by push_cast; linarith)
  have line : g.device.delta = 0+q^14*(y*(1-g.device.a⁻¹)) := by
    change g.edge-1/g.edge = 0+q^14*(y*(1-g.edge⁻¹))
    have h : q^14*y = g.edge+1 := by linarith
    rw [← mul_assoc,h]
    have ne := a.fit.edge_ne
    field_simp
    ring
  rw [line]
  refine (Pane.start ((Film.zero 14).plus_tail mem size) ?_).change ?_
  · unfold stock
    omega
  · decide

end Glass
end MatrixMortality.ReturnHinge
