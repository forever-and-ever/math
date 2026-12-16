import Planar.RelayBinary

/-! # Sign cover of the score

The two sheets differ by the sign of the first coordinate. A reflection
switches sheets and becomes a lower unipotent. A tick is normalized by
the same scalar on the whole column.
-/

namespace Planar.Relay

/-- Signed change of coordinates on one sheet. -/
def signed (s : Bool) (v : Column) : Column :=
  (if s then -v.1 else v.1, v.2)

/-- The sheet at the right endpoint of a letter. -/
def across (s : Bool) : Stroke → Bool
  | .reflect => !s
  | _ => s

/-- Each tick accounts for five factors of the integer base. -/
def weight : Stroke → Nat
  | .tick => 5
  | _ => 0

namespace Base

/-- The common scalar removed by determinant normalization. -/
def shrink (p : Base) (n : Nat) (x : Column) : Column :=
  (x.1/p.q^n, x.2/p.q^n)

/-- Positive spellings, indexed by the sheet at the left endpoint. -/
def code (p : Base) (s : Bool) : Stroke → List Bool
  | .still => []
  | .reflect => if s then p.shear else p.undo
  | .tick => copies p.zoom 5
  | .plus => if s then p.back else [false]
  | .minus => if s then [false] else p.back
  | .forecast => if s then copies p.back (p.height Shuttle.Scale.beat)
    else add (p.height Shuttle.Scale.beat)

/-- Four quarter turns allow a silent operation to consume a nonempty word. -/
def token (p : Base) (s : Bool) (a : Stroke) := [true,true,true,true] ++ p.code s a

theorem nonempty (p : Base) (s : Bool) (a : Stroke) : p.token s a ≠ [] := by
  simp [token]

theorem cover (p : Base) (s : Bool) (a : Stroke) (v : Column) :
    p.run (p.token s a) (signed (across s a) v) =
    p.shrink (weight a) (signed s (a.act p.clock v)) := by
  obtain ⟨x,y⟩ := v
  rw [token, join, full]
  cases a with
  | still => simp [code, run, render, across, Stroke.act, shrink, weight]
  | reflect =>
    cases s <;> simp only [code, across, signed, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      if_false, if_true, neg_neg, lower, raise, weight, shrink, pow_zero, div_one, Stroke.act,
      ← sub_eq_add_neg]
  | tick =>
    have eq : p.q^10 = p.q^5*p.q^5 := by rw [← pow_add]
    have act (u : Rat) : p.q^5*(u : Rat) = p.clock.Z*u/p.q^5 := by
      rw [p.base, eq, mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 5 p.nz)]
    cases s <;> simp only [code, across, signed, Bool.false_eq_true, if_true, if_false,
      stretch, weight, shrink, Stroke.act, act, mul_neg]
  | plus =>
    cases s <;> simp [code, across, signed, minus, unit, weight, shrink, Stroke.act] <;> ring
  | minus =>
    cases s <;> simp [code, across, signed, minus, unit, weight, shrink, Stroke.act]
    ring
  | forecast =>
    cases s <;> simp [code, across, signed, translate, retreat, weight, shrink, Stroke.act,
      height_cast] <;> ring

theorem scales (p : Base) (w : List Bool) (n : Nat) (v : Column) :
    p.run w (p.shrink n v) = p.shrink n (p.run w v) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change p.letter a (p.run w _) = p.shrink n (p.letter a (p.run w v))
    rw [ih]
    cases a <;> ext <;> simp [shrink, letter] <;> ring

theorem shrink_add (p : Base) (i j : Nat) (v : Column) :
    p.shrink i (p.shrink j v) = p.shrink (i+j) v := by
  rw [shrink, shrink, shrink, pow_add]
  ring_nf

end Base

end Planar.Relay
