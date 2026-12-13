import Planar.Tick
import Planar.Ratios

/-!
# Six control words over the fractions

Each UV or VU pair doubles the control residue, with offsets
differing by one half. By choosing the order of consecutive pairs we
can write a binary number. Its value modulo the product of the four
dials sets both the return phase and the action on the other dials.

The bits below are in execution order, least significant first,
with zero for U and one for V. The kernel checks the complete
words, including the alternatives not taken.
-/

namespace Planar.Shuttle

/-- Phase modulus, coprime to the three dials. -/
abbrev pitch := 8796093022193
/-- Product of all four moduli. -/
abbrev stepSize := 695841162430323265958083692925
/-- Phase between two complete words. -/
abbrev hub := 87654321
/-- Exponent units transferred per tick. -/
abbrev unit := 120

namespace Ratio

/-- Multiplier modulo the product of the four moduli. -/
def coefficient : Ratio → Nat
  | two => (stepSize+3)/2
  | three => (2*stepSize+4)/3

/-- Only V adds one. -/
def ink : Ratio → Nat
  | two => 0
  | three => 1

/-- U sends z to 3z/2. V sends z to 4z/3+1. -/
def go (r : Ratio) (z : Nat) := (r.coefficient*z+r.ink)%stepSize

/-- Phase projection of go. -/
def hop (r : Ratio) (z : Nat) := (r.coefficient*z+r.ink)%pitch

/-- The other choice at this phase. -/
def other : Ratio → Ratio
  | two => three
  | three => two

end Ratio

namespace Paths
open Ratio

private def switches : Side → Pen → Nat
  | .left,.still =>
    0xb4cd552b334b4ad32cb4b32ccab353554d534b34d54cad553532b2ccad332d3554d54d532aacb2cb352aab2ab54d352ab34b5334ccab53532d555554
  | .left,.first =>
    0xb54d2b4b35352aaab34b4cb2cb534aaaad4ab2d2caacb2b55554d32b54b52d2d34acb2d55332d2ab52cb2d4d34acad34aaab2ad52cad4d4d4cd534cc
  | .left,.second =>
    0xcad4d4ab32cd32d2cb2ab52ad52ccb2b4cb32cd553352b53554d34d2d532b5352d34ad4ccd32accb4d32b4d3532b553552cccb52ad334b34acb2d4aa
  | .right,.still =>
    0x3554b4acb4b52aad2d52ab4cccb2cd34d2ccad34ad2d4d32d54b4ad52acad32ccb2b554b354d2b34accad54ab34d534cb2d4d4b4d4aab354aad3532cab4b4cb2cd534b4cb2d2acd52ccb55535354cd32d4d55332d32ab354cb4d
  | .right,.first =>
    0x2d4b54b3354ab4b32cd532b555334aab2ad2aab332cab5335334b32accaab52accd335534b32ccb2d34b4aaab4d2cb32aab354b2d54cb55553534caab553534cd4b2cb4b2cad4d54acad32d334cb532ccd2b2b54ab4ad52aad2b
  | .right,.second =>
    0x552d5352d4ad33333534b4d52cd54d3332d34b2d52cb2b54ad2aad52b2b4ab2b52d334acb32d334ad32b4b52ab55352d52b2d4d2acccb2b5354d2b34d2acb2caab2ad4d554cb52aab2b553532d55553532ad2ccd2d334b3332b3

/-- One bit per fraction, in order of execution. -/
def bits : Nat → Nat → List Ratio
  | 0,_ => []
  | n+1,x => (if x%2=0 then two else three)::bits n (x/2)

/-- Four letters distinguish the six words. -/
def stem (s : Side) (p : Pen) := bits 4 (switches s p)

/-- A tail shared by all three choices of pen. -/
private def push : Side → List Ratio
  | .left => List.replicate 360 two
  | .right => List.replicate 120 three

/-- Remainder after the stem. -/
def rest (s : Side) (p : Pen) := bits (if s=.left then 476 else 716) (switches s p/16) ++ push s

/-- The full fraction word. -/
def word (s : Side) (p : Pen) := stem s p ++ rest s p

/-- Phase reached from x by reading letters in order. -/
def pose : Nat → List Ratio → Nat
  | x,[] => x
  | x,r::rs => pose (r.hop x) rs

/-- Distinguished phase at the end of a stem. -/
def notch (s : Side) (p : Pen) := pose hub (stem s p)

/-- Phases that carry no control test. -/
def ordinary (x : Nat) : Bool :=
  x != hub && x != notch .left .still && x != notch .left .first &&
  x != notch .left .second && x != notch .right .still &&
  x != notch .right .first && x != notch .right .second

end Paths
end Planar.Shuttle
