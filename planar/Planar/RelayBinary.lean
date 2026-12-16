import Planar.RelayExpand

/-!
# Two positive generators for the pulse alphabet

Use the determinant-one matrices U = (1,1;0,1) and J = (0,−p;1/p,0).
Every macro below is a positive word. The two signs of a column chart
will absorb the negative determinant of a reflection.
-/

namespace Planar.Relay

/-- No primality assumption is needed on the integer scale. -/
abbrev Base := {p : Nat // 2 ≤ p}

namespace Base

/-- Scale of the order-four matrix. -/
abbrev q (p : Base) : Rat := p.val

theorem positive (p : Base) : 0 < p.q :=
  Nat.cast_pos.mpr ((by decide : 0 < 2).trans_le p.property)

theorem nz (p : Base) : p.q ≠ 0 := p.positive.ne'

/-- Use integer remainders. At p = 2 the width is already 1024. -/
def clock (p : Base) : Clock where
  z := ↑(p.val^10)
  ring := (Int.castRingHom Rat).range
  mem := RingHom.mem_range.mpr ⟨↑(p.val^10 : Nat), by
    rw [Subring.coe_natCast]; simp⟩
  pos := by rw [Subring.coe_natCast]; exact Nat.cast_pos.mpr (pow_pos (by have := p.property; omega) _)
  clear := by
    intro d small a mem eq
    obtain ⟨m, rfl⟩ := RingHom.mem_range.mp mem
    have high : 1000 < p.val^10 := (show 1000 < 2^10 by decide).trans_le
      (Nat.pow_le_pow_left p.property 10)
    have hit : d = (↑(p.val^10 : Nat) : Int)*m := by
      rw [Subring.coe_natCast] at eq
      change (d : Rat) = ↑(p.val^10 : Nat)*(m : Rat) at eq
      exact_mod_cast eq
    refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨m, hit⟩ ?_
    rw [Int.natAbs_natCast]
    have bound := abs_le.mp small
    omega

theorem base (p : Base) : p.clock.Z = p.q^10 := by
  change ((↑(p.val^10 : Nat) : Sieve.R) : Rat) = _
  rw [Subring.coe_natCast, Nat.cast_pow]

/-- Numerator appearing in a terminal column. -/
def height (p : Base) (k : Nat) := (p.val^10)^k

theorem height_cast (p : Base) (k : Nat) : (p.height k : Rat) = p.clock.Z^k := by
  rw [height, Nat.cast_pow, Nat.cast_pow, base]

/-- The two letters, in the order U, J. -/
def letter (p : Base) : Bool → Column → Column
  | false, (x, y) => (x+y, y)
  | true, (x, y) => (-p.q*y, x/p.q)

/-- Product action on a column. -/
abbrev run (p : Base) := render p.letter

theorem unit (p : Base) (x y : Rat) : p.run [false] (x,y) = (x+y, y) := rfl

theorem quarter (p : Base) (x y : Rat) : p.run [true] (x,y) = (-p.q*y, x/p.q) := rfl

theorem join (p : Base) (w v : List Bool) (x : Column) :
    p.run (w ++ v) x = p.run w (p.run v x) := render_add _ _ _ _

theorem twice (p : Base) (x y : Rat) : p.run [true, true] (x,y) = (-x, -y) := by
  change (-p.q*(x/p.q), -p.q*y/p.q) = _
  have := p.nz
  ext <;> dsimp <;> field_simp

theorem full (p : Base) (x : Column) : p.run [true, true, true, true] x = x := by
  obtain ⟨x,y⟩ := x
  rw [show [true, true, true, true] = [true,true] ++ [true,true] by rfl, join, p.twice x y, twice]
  simp

/-- A positive translation of integer length. -/
def add (n : Nat) := List.replicate n false

theorem translate (p : Base) (n : Nat) (x y : Rat) :
    p.run (add n) (x,y) = (x+n*y, y) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, add_zero]; rfl
  | succ n ih =>
    rw [show add (n+1) = [false] ++ add n from List.replicate_succ, join, ih, unit]
    push_cast; ring_nf

/-- Lower unipotent of coefficient −1. -/
def shear (p : Base) := [true] ++ add (p.val^2) ++ [true, true, true]

theorem lower (p : Base) (x y : Rat) : p.run p.shear (x,y) = (x, y-x) := by
  rw [shear, join, join, show [true,true,true] = [true,true] ++ [true] by rfl, join, p.quarter x y,
    twice, translate, quarter, Nat.cast_pow]
  change (-p.q*(-(x/p.q)), (-(-p.q*y)+p.q^2*(-(x/p.q)))/p.q) = _
  have := p.nz
  ext <;> dsimp <;> field_simp
  ring

/-- A quarter turn of unit scale. -/
def turn (p : Base) := [false] ++ p.shear ++ [false]

theorem rotate (p : Base) (x y : Rat) : p.run p.turn (x,y) = (y, -x) := by
  rw [turn, join, join, p.unit x y, lower, unit]
  ring_nf

/-- The inverse translation has a positive spelling. -/
def back (p : Base) := p.shear ++ [false] ++ p.turn ++ [true,true]

theorem minus (p : Base) (x y : Rat) : p.run p.back (x,y) = (x-y, y) := by
  rw [back, join, join, join, twice, rotate, unit, lower]
  ring_nf

/-- Repetition of a whole binary word. -/
def copies (w : List Bool) : Nat → List Bool
  | 0 => []
  | n+1 => w ++ copies w n

theorem retreat (p : Base) (n : Nat) (x y : Rat) :
    p.run (copies p.back n) (x,y) = (x-n*y, y) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, sub_zero]; rfl
  | succ n ih =>
    rw [copies, join, ih, minus]
    push_cast; ring_nf

/-- Lower unipotent of coefficient 1. -/
def undo (p : Base) := p.turn ++ p.back ++ p.turn ++ [true,true]

theorem raise (p : Base) (x y : Rat) : p.run p.undo (x,y) = (x, y+x) := by
  rw [undo, join, join, join, twice, p.rotate (-x) (-y), minus, rotate]
  ring_nf

/-- Diagonal dilation by p and its reciprocal. -/
def zoom (p : Base) := [true] ++ p.turn

theorem diagonal (p : Base) (x y : Rat) : p.run p.zoom (x,y) = (p.q*x,y/p.q) := by
  rw [zoom, join, rotate, quarter]
  ring_nf

theorem stretch (p : Base) (n : Nat) (x y : Rat) :
    p.run (copies p.zoom n) (x,y) = (p.q^n*x,y/p.q^n) := by
  induction n with
  | zero => rw [pow_zero, one_mul, div_one]; rfl
  | succ n ih =>
    rw [copies, join, ih, diagonal, pow_succ]
    ring_nf

end Base
end Planar.Relay
