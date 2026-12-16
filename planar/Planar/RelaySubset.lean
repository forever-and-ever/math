import Planar.RelayTrim

/-!
# Exact membership on the positive powers of one unipotent

Normalize an accepting product by left multiplication in the same
language. The known scale of the successful column removes the diagonal;
a single lower triangular correction removes the other coefficient.
-/

namespace Planar.Relay
open Mortality Shuttle

/-- Determinant of the pair of columns. -/
def area (x y : Column) := x.1*y.2-y.1*x.2

/-- Linear combination of two columns. -/
def mix (x y : Column) (a b : Rat) : Column := (a*x.1+b*y.1, a*x.2+b*y.2)

variable {g : Scale} {p : Base} {u w : List Bool} {n N : Nat}

theorem Base.area (p : Base) (w : List Bool) (x y : Column) :
    Relay.area (p.run w x) (p.run w y) = Relay.area x y := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [← ih]
    change Relay.area (p.letter a (p.run w x)) (p.letter a (p.run w y)) = _
    have nz := p.nz
    cases a with
    | false => simp only [Relay.area, letter]; ring
    | true => simp only [Relay.area, letter]; field_simp; ring

theorem Base.linear (p : Base) (w : List Bool) (x y : Column) (a b : Rat) :
    p.run w (mix x y a b) = mix (p.run w x) (p.run w y) a b := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change p.letter i (p.run w _) = mix (p.letter i (p.run w x)) (p.letter i (p.run w y)) a b
    rw [ih]
    cases i <;> simp only [letter, mix] <;> ring_nf

/-- The product is the exact determinant-one translation by N. -/
def Writes (p : Base) (w : List Bool) (N : Nat) :=
  ∀ x y, p.run w (x,y) = (x+N*y, y)

/-- Membership in the image of a language, restricted to U^N. -/
def Contains (p : Base) (L : Language Bool) (N : Nat) :=
  ∃ w ∈ L, Writes p w N

theorem Base.action (hit : p.run w (-(N : Rat),1) = (0,1/p.q^n)) (x y : Rat) :
    p.run w (x,y) =
      (p.q^n*(x+N*y), (x+N*y)*(p.run w (1,0)).2 + y/p.q^n) := by
  have det := p.area w (1,0) (-N,1)
  rw [hit] at det
  have a : (p.run w (1,0)).1 = p.q^n := by
    simp only [Relay.area, zero_mul, mul_one, sub_zero, mul_zero, ← mul_div_assoc] at det
    exact (div_eq_iff (pow_ne_zero n p.nz)).mp det |>.trans (one_mul _)
  have eq : mix (1,0) (-(N : Rat),1) (x+N*y) y = (x,y) := by
    simp only [mix]
    ring_nf
  rw [← eq, p.linear, hit, mix, a]
  ring_nf

theorem script_prefix (left : Fringe p u) (ok : w ∈ script p g) :
    u ++ w ∈ script p g := by
  obtain ⟨v, s, t, padding, path, rfl⟩ := ok
  exact ⟨_, s, t, left.join padding, path, (List.append_assoc ..).symm⟩

theorem normalize (ok : w ∈ script p g) (hit : p.run w (-(N : Rat),1) = (0,1/p.q^n)) :
    Contains p (script p g) N := by
  obtain ⟨u, good, shift⟩ := Fringe.correct (((p.spine w).power n).neg)
  refine ⟨_, script_prefix (good.join (Fringe.repeat p .squeeze n)) ok, ?_⟩
  intro x y
  rw [Base.pad, p.join, p.join, Base.action hit, p.contract, shift]
  have nz := p.nz
  ext <;> dsimp <;> field_simp
  ring

/-- For every integer p at least two, one fixed regular binary language
has a recursively enumerable hard product set, even on the ray U^N. -/
theorem powers (g : Scale) (p : Base) (m : Nat) :
    Contains p (script p g) (query g p m) ↔ SourceMachine.U2Halts m := by
  constructor
  · rintro ⟨w, ok, product⟩
    exact (incidence g p m).mp ⟨w, ok, by rw [product]; simp⟩
  · intro halt
    obtain ⟨w, ok, _, hit⟩ := victory g p m halt
    exact normalize ok hit

end Planar.Relay
