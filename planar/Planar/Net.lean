import Planar.Gains

/-! # A finite exclusion test for raw prefixes -/

namespace Planar.Sieve
open Mortality Tape Spell

open Shadow

/-- Rounded endpoints of the image of [0,1]. -/
structure Cell where
  /-- Image of 0. -/
  a : Shadow
  /-- Image of 1. -/
  b : Shadow

namespace Cell

/-- The empty prefix. -/
def start : Cell := ⟨⟨0,0⟩,⟨grid,1⟩⟩

/-- Append one letter at the right of the prefix. -/
def child (c : Cell) (bit : Bool) : Cell :=
  if bit then ⟨c.b,c.b.blend c.a right⟩ else ⟨c.a.blend c.b left,c.a⟩

/-- Approximate the image of a word. -/
def trace := List.foldl child start

/-- Two copies of the zero word suffice at both places. -/
def center := (trace (zero++zero)).a

/-- The shift from zero to one. -/
def pitch : Shadow :=
  let x := (trace zero).a
  let y := (trace one).a
  ⟨y.r-x.r,y.m-x.m⟩

/-- Least integer digit whose window can reach the left endpoint. -/
def lower (x : Int) := max (-450) (-((center.r-x+5000000)/pitch.r))

/-- Largest integer digit whose window can reach the right endpoint. -/
def upper (y : Int) := min 450 ((y-center.r+5000000)/pitch.r)

/-- At depth k in left letters, a possible stream must agree with
one endpoint through k+1 places. -/
def misses (c : Cell) (k : Nat) (d : Int) :=
  let m := P^(min (k+1) 22)
  let r := center.m+pitch.m*d
  (c.a.m-r)%m != 0 && (c.b.m-r)%m != 0

/-- Test the grid, then the residues. Below eight left letters, all
digits have the same residue. Above, test only singleton intervals. -/
def reject (c : Cell) (k : Nat) :=
  let lo := lower (min c.a.r c.b.r)
  let hi := upper (max c.a.r c.b.r)
  decide (hi<lo) || (if k<8 then c.misses k 0 else lo==hi && c.misses k lo)

/-- The prefix excludes both the inverse reflection and the target. -/
def shut (c : Cell) :=
  let x := (c.a.blend c.b center).r
  decide (upper (x+5000000) < lower (x-5000000))

/-- Discard a prefix, recognize a complete word, or inspect both children. -/
def test : Nat → List Bool → Nat → Cell → Bool
  | 0,_,_,_ => false
  | n+1,w,k,c =>
    (w==zero || w==one || w==mark) || c.reject k ||
      ((w.isEmpty || c.shut) &&
      test n (w++[false]) (k+1) (c.child false) &&
      test n (w++[true]) k (c.child true))

-- An accepted word has 42 raw letters. The test has one extra level
-- to inspect its endpoint; the complete binary search is reduced in the kernel.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem closed : test 43 [] 0 start=true := by decide +kernel

end Cell

end Planar.Sieve
