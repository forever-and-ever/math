import Planar.Tick
import Planar.Ratios

/-!
# Six words over the fractions

UV and VU both multiply by four. Their constant terms differ by a
half. This gives 431 binary switches per word between the initial
letter and the common tail. The bits below are in execution order,
least significant first, with zero for U and one for V.

The three dial moduli all divide 4^72−1. Three copies of a switch at
spacings of 72 supply one base-four digit. Interchanging two switches
72 apart leaves the dials unchanged and tunes the phase: modulo 2^43−1
the powers of four rotate through all 43 binary places. The proof checks
the words directly, including the exits not taken.
-/

namespace Planar.Shuttle

/-- Phase modulus, coprime to the three dials. -/
abbrev pitch := 8796093022207
/-- Product of all four moduli. -/
abbrev stepSize := 9223383327023257568100092337715
/-- Phase between two complete words. -/
abbrev hub := 87654321
/-- Exponent units transferred per tick. -/
abbrev unit := 432

namespace Ratio

/-- Multiplier modulo the product of the four moduli. -/
def coefficient : Ratio → Nat
  | two => (stepSize+3)/2
  | three => (stepSize+8)/3

/-- Only V adds one. -/
def ink : Ratio → Nat
  | two => 0
  | three => 1

/-- U sends z to 3z/2. V sends z to 8z/3+1. -/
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
    0xab2b4cb2d34b35355354aaad52ab4ccb4aad332b54b2d4cb4d34ad55532d2b4aacb54d35332b352ad2cd4b34cb33534b4acab54cccb4ccb2b554cb554d4acb52ab4d4cd2b4cb552d5332b4d34ccd2d4d34ad54b2b32d4b34aad2b5332b55352cb2cd5332ad34b54b52ccd2ca
  | .left,.first =>
    0xcb32b54b52caab4cd52b4cb4aab4ccb2b552d2d32d3552ccd32ccb2b34d2b2cd4b2d4aaad333534d4b554d4ccacad4caad4ad2b554d5532d4cb52acd4b5552cacad2acd52d4b2ad354ad4d32ab54cb4aad35352d532ad2b4d52caacd34ab4d34b34d4ad4b4aaacd54ccb5352
  | .left,.second =>
    0xacb2d32ad4b4d534cd2b55334b54b34b35334b54b4aad3554cb4b2d4acd534d552d4b2b2cd5332aab2b34cb552ad52ad3552ccb4b55352b4ad5535554ccb4cacab2d34d554cd4cb33335554d5554d354b35354d2cb2aab32b34ccb32b34d4cb2cccaccd2cb2b4b4b52d3354c
  | .right,.still =>
    0x2ad2b4cab2aaacd5332ad4ab4b2d54d2acb2acd2b54aacad34b54b4d334d2d2cb3352aaab2d2b54b32ccb4b4ab332d4b2d53354d534caccccd2b4cb4d4d2cad4d354d54b334cacd4caacd2cacb2ad34d352b2cab2ab4ccb3532b332d532b3334d52b34b4ccd52d4b534b2ab3
  | .right,.first =>
    0x35334accd2b52ab4b335554b54d4cab4b34d3532cd4d4ab52ab5333532b5354b4b32b2acd53334ccb2ab4ab4cb53334ab4b32aad34b34aacd52cad4ad32ad2aab54b4aad2b54cd4d4aaaacb54ad2ab4d2d554ab4b552d4ab32b2b2b4d2d34cb53355532ab4cab552d2b2ad2d
  | .right,.second =>
    0x2cccccb4d4cb52b4cd2b32d334d33334ab4d34accb54acaad5352b4d2d4cb5334b4cb52d354ccb2ccb52d355532d4acb32d534acd54b4b4d334b352cb32cad4cb4cd34d554ab34cb3352d34cd352d35352b34b32cb2aab54cb34cb54b2d2cd52aab2b5352b2d532d4acacab5

/-- One bit per fraction, in order of execution. -/
def bits : Nat → Nat → List Ratio
  | 0,_ => []
  | n+1,x => (if x%2=0 then two else three)::bits n (x/2)

/-- Four letters distinguish the six words. -/
def stem (s : Side) (p : Pen) := bits 4 (switches s p)

/-- A tail shared by all three choices of pen. -/
private def push : Side → List Ratio
  | .left => List.replicate 1296 two
  | .right => List.replicate 432 three

/-- Remainder after the stem. -/
def rest (s : Side) (p : Pen) := bits 860 (switches s p/16) ++ push s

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
