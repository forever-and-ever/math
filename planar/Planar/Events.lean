import Planar.Funding
import Planar.Ratios
import Mathlib.Tactic.DeriveFintype

/-!
# Pulse grammar with an unbounded burst

At a fixed clock position the map (A,B) ↦ (−A,B−A) is a reflection:
it negates the numerator and fixes the line A = 0 pointwise.
It can recur after h positions. At the first subsequent pulse the entire
burst has a closed form: multiply both coordinates by 1+Z^h to telescope the
alternating geometric sum. The parity of the initial gap fixes the sign,
because h is odd and the final arithmetic gap is even.
-/

namespace Planar.Sieve.Calendar

/-- Positions at which a pulse is sought. -/
inductive Band
  | reflection | waitFour | waitSix | waitThree
  | twice | pair | due | notch | long | short | tail | last | pay
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Fintype

/-- The even lift of a phase modulo 41. -/
def tint (k : Int) := (42*k)%82

/-- Sign after a burst ending at an even gap. -/
def polarity (k : Int) : Int := if k%2=0 then -1 else 1

/-- The first pulse after the reflection fixes the next position. -/
def burstExit : Int → Int → Option Band
  | 8,-1 => some .twice
  | 4,-1 => some .reflection
  | 8,1 => some .pair
  | 4,1 => some .due
  | 9,1 => some .waitSix
  | 3,1 => some .notch
  | 6,-1 => some .long
  | 3,-1 => some .tail
  | _,_ => none

/-- Ordinary pulses, with distance taken modulo 82. -/
def plain : Band → Int → Int → Option Band
  | .twice,8,-1 => some .reflection
  | .pair,4,1 => some .waitFour
  | .due,8,-1 => some .pay
  | .notch,6,-1 => some .waitThree
  | .long,12,1 => some .short
  | .short,44,-1 => some .reflection
  | .tail,6,1 => some .last
  | .last,50,-1 => some .pay
  | _,_,_ => none

/-- Three positions offer a delayed reflection instead of an ordinary pulse. -/
def waitFor : Band → Option Int
  | .waitFour => some 4
  | .waitSix => some 6
  | .waitThree => some 44
  | _ => none

/-- The two invoice phases and the return to the length register. -/
def reserved (i : Int) := i==12 || i==37 || i==38

/-- Successful continuations in coordinates at the most recent pulse. -/
abbrev Live := Band → Rat → Rat → Prop

/-- The pulse following a reflection or burst. The final alternative includes
every positive number of extra applications. -/
def burst (z : R) (h : Int) (x : Live) (k d : Int) (v b : Rat) : Prop :=
  reserved (k%41) ∨
    ∃ j, burstExit (k%41) (polarity k*d)=some j ∧
      ((k%2=0 ∧ let y := b-(z : Rat)^k*v
        x j (-v+d*y) y) ∨
       ∃ f : Int, 4*h<f ∧ f%82=tint k ∧ (if k%2=0 then 2 else 1)*h≤k-f ∧
         let p := (z : Rat)^h
         let c : Rat := polarity k
         let y := (1+p)*b+(c*(z : Rat)^f-(z : Rat)^(k+h))*v
         x j (c*(1+p)*v-c*d*y) y)

/-- All possible successors of the first pulse. -/
def event (z : R) (h : Int) (x : Live) (s : Band) (k d : Int) (v b : Rat) : Prop :=
  4*h<k ∧
    ((∃ j, plain s (k%82) d=some j ∧ x j (v-d*b) b) ∨
     (∃ r, waitFor s=some r ∧ ∃ m : Int, 4*h<m ∧ 4*h<k-m ∧ m%82=(k-r)%82 ∧
       x .reflection ((z : Rat)^m*v) b) ∨
     (s=.reflection ∧ burst z h x k d v b) ∨ s=.pay)

/-- A reflection now, or after a permitted wait, cannot return at phase 12.
Any number of extra beats leaves the phase modulo 41 unchanged. -/
def offRegister (s : Band) (k : Int) : Bool :=
  (s != .reflection || k%41 != 12) &&
    match waitFor s with
    | none => true
    | some r => (k-r)%41 != 12

/-- The cost bounds control the real tails; the low coefficient tests divisibility. -/
def pulseLaw (z : R) (h : Int) (x : Live) (lane : Band) (k : Int)
    (A : Subring Rat := localRing) : Prop :=
  ∀ d v b, (0 : Int)<k → d≠0 → |d|<100 → Low z v d A →
    Funded z v 800 → Funded z b 800 →
    x lane ((z : Rat)^k*v) b → event z h x lane k d v b

/-- The planar reader checks every gap. -/
def Follows (z : R) (h : Int) (x : Live) : Prop :=
  ∀ lane k, pulseLaw z h x lane k

/-- The division proof needs only gaps that cannot return at the register phase. -/
def OffRegisterLaw (z : R) (h : Int) (x : Live) (A : Subring Rat := localRing) : Prop :=
  ∀ lane k, offRegister lane k → pulseLaw z h x lane k A

/-- The output is the same fraction of the total as the first gap. -/
def Landings (z : R) (x : Live) (a b : Int) : Prop :=
  (a=2*b ∨ a=3*b) ∧ x .pay ((z : Rat)^a) (1+(z : Rat)^a)

end Planar.Sieve.Calendar
