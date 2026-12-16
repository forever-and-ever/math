import MatrixMortality.ReturnParser

/-!
# Spelling a first instruction

All four alternatives use positive words. The negative exponents in
the prefix calculation pay for previously stripped letters, not for
inverses in the generated monoid.
-/

namespace MatrixMortality.ReturnHinge

/-- A physical path of some finite length. -/
def Live {q : ℚ} (g : Dial q) (s : Place q) (x : ℚ) := ∃ k, g.Trail s k x

variable {q x y z : ℚ} {s : Place q} {g : Dial q} {n m : ℕ} {d : ℤ}

namespace Live

theorem turnOn (a : Live g s x) (k : ℕ) : Live g s (g.v^k*x) := by
  obtain ⟨n,h⟩ := a
  exact ⟨n+k,Dial.toggles h k⟩

theorem pulse (a : Live g s x) : Live g s (1+g.device.u*x) := by
  obtain ⟨n,h⟩ := a
  exact ⟨n+1,.reset h⟩

private def five (g : Dial q) (x : ℚ) :=
  1+g.device.u*(1+g.device.u*(1+g.device.u*(1+g.device.u*(1+g.device.u*x))))

private theorem stroke (a : Live g s x) : Live g s (five g x) :=
  a.pulse.pulse.pulse.pulse.pulse

private theorem blank (a : Live g s x) (f : g.Fit s) : Live g s (pre g 0 0 x) := by
  have actual := (((a.turnOn 5).pulse.turnOn 2).pulse).stroke
  have eq : spell g plainZero x = five g (1+g.device.u*(g.v^2*(1+g.device.u*(g.v^5*x)))) := by
    have nz := f.vneg.ne
    norm_num [plainZero,spell,five,f.slope,Dial.u,zpow_neg]
    field_simp
  rw [← f.plain_zero,eq]
  exact actual

private theorem marked (a : Live g s x) (f : g.Fit s) : Live g s (pre g 1 0 x) := by
  have actual := (((a.turnOn 6).pulse.turnOn 1).pulse).stroke
  have eq : spell g plainOne x = five g (1+g.device.u*(g.v^1*(1+g.device.u*(g.v^6*x)))) := by
    have nz := f.vneg.ne
    norm_num [plainOne,spell,five,f.slope,Dial.u,zpow_neg]
    field_simp
  rw [← f.plain_one,eq]
  exact actual

private theorem fire (a : Live g s x) (f : g.Fit s) : Live g s (pre g 0 g.mask x) := by
  have actual := ((a.turnOn 5).pulse.pulse.turnOn 2).stroke
  have eq : spell g writeZero x = five g (g.v^2*(1+g.device.u*(1+g.device.u*(g.v^5*x)))) := by
    have nz := f.vneg.ne
    norm_num [writeZero,spell,five,f.slope,Dial.u,zpow_neg]
    field_simp
  rw [← f.write_zero,eq]
  exact actual

theorem gate (a : g.Gate s n z) (f : g.Fit s)
    (line : x+g.mask = g.base-g.gain*z) : Live g s (g.data (1+q^7*x)) := by
  have actual : Live g s (g.device.jump (g.t+g.d*z)) := ⟨n,a.trail⟩
  have eq (y : ℚ) : spell g early (g.v^(-3:ℤ)*y) = five g (g.v^2*y) := by
    have nz := f.vneg.ne
    norm_num [early,spell,five,f.slope,Dial.u,zpow_neg]
    field_simp
  rw [← pre_eq,line,← f.activate,eq]
  exact (actual.turnOn 2).stroke

theorem plain (a : Live g s (g.data x)) (f : g.Fit s) (bit : d = 0 ∨ d = 1) :
    Live g s (g.data (d+q^7*x)) := by
  rw [← pre_eq g x 0,add_zero]
  rcases bit with rfl|rfl
  · rw [Int.cast_zero]; exact a.blank f
  · rw [Int.cast_one]; exact a.marked f

theorem write (a : Live g s (g.data (x+g.mask))) (f : g.Fit s) :
    Live g s (g.data (0+q^7*x)) := by
  rw [← pre_eq g x g.mask]
  exact a.fire f

end Live

theorem Read.realize (f : g.Fit s) (read : Read g s d x n) (m : ℕ) :
    Live g s (g.v^m*g.data (d+q^7*x)) := by
  refine Live.turnOn ?_ m
  cases read with
  | plain bit t => exact Live.plain ⟨_,t⟩ f bit
  | write eq t =>
    rw [eq,Int.cast_zero]
    exact Live.write ⟨_,t⟩ f
  | @reflect k z one low line t =>
    have nz : 1-z ≠ 0 := ((Reads.one.sub low).alter (by ring : (1:ℚ)-0=1)).unit.1
    have eq : flip z = 1-1/(1-z) := by simpa using flip_eq nz
    rw [eq,← f.point] at t
    rw [one,Int.cast_one]
    exact Live.gate (.reflect nz t) f (by rw [line]; ring)
  | finish one line =>
    rw [one,Int.cast_one]
    have eq : g.device.delta+1-g.edge = 1-1/g.edge := by
      change g.edge-1/g.edge+1-g.edge=_
      ring
    rw [eq] at line
    exact Live.gate .stop f line

/-- Exact dictionary of the five-digit reader in both directions. -/
theorem Reader.read_iff {T D N : ℕ} (a : Reader g s T D N) {b c : ℤ} {ds : List ℤ}
    (size : Bounded s D (d::b::c::ds) x) (len : ds.length=2)
    (safe : Safe d (b::c::ds)) (quiet : d=1 → b= -2 → c=0) (start : m ≤ 6) :
    Live g s (g.v^m*g.data (pack q (d::b::c::ds) x)) ↔
      ∃ k, Read g s d (pack q (b::c::ds) x) k := by
  constructor
  · rintro ⟨_,path⟩
    obtain ⟨k,_,h⟩ := a.parse size len safe quiet start path
    exact ⟨k,h⟩
  · rintro ⟨k,h⟩
    rw [pack]
    exact h.realize a.glass.fit m

end MatrixMortality.ReturnHinge
