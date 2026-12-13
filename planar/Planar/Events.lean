import Planar.Leading
import Planar.Ratios
import Mathlib.Tactic.DeriveFintype

/-!
# The pulse language

A pulse is named by its sign and its distance from the preceding
event modulo seven. An immediate split takes place at that pulse;
a delayed split takes place strictly before the following one. The
cash test needs only the phase of the first residual pulse. Phase
four is reserved for a separate timer, not an arithmetic successor.
-/

namespace Planar.Sieve.Calendar
open Planar.Shuttle

/-- The six positions in the pulse grammar. -/
inductive Band
  | split | either | later | one | three | pay
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Fintype

/-- Transition at a nonzero pulse. -/
def advance : Band → Int → Int → Option Band
  | .split,1,1 => some .split
  | .split,2,1 => some .either
  | .split,3,1 => some .later
  | .split,6,1 => some .three
  | .split,1,-1 | .split,3,-1 => some .pay
  | .either,2,1 => some .one
  | .one,1,-1 | .three,3,-1 => some .split
  | _,_,_ => none

/-- Two positions allow a delayed split. -/
def Band.wait (s : Band) := s==.either || s==.later

/-- Which transitions subtract the residual numerator from the denominator? -/
def Band.shear (s : Band) := s==.split || s==.pay

/-- Success from an arithmetic position, in unshifted coordinates. -/
abbrev Live := Band → Rat → Rat → Prop

/-- A delayed split leaves f positions before the pulse. -/
def tested (z : Int) (x : Live) (k : Int) (v b : Rat) : Prop :=
  ∃ f : Int, 4<f ∧ 4<k-f ∧ f%7=(k-3)%7 ∧
    let u := (z : Rat)^f*v
    x .split u (b-u)

/-- Necessary continuations of a pulse at distance k. -/
def event (z : Int) (x : Live) (s : Band) (k d : Int) (v b : Rat) : Prop :=
  (s=.split → 4<k) ∧
    ((∃ j, advance s (k%7) d=some j ∧
      let r := v-d*b
      x j r (if j.shear then b-r else b)) ∨
    (s.wait ∧ tested z x k v b) ∨ (s=.pay ∧ k%7=2) ∨
    (s=.split ∧ k%7=4))

/-- No bound is assumed on the number of pulses. -/
def Follows (z : Int) (x : Live) : Prop :=
  ∀ lane k d v b, (0 : Int)<k → d≠0 → |d|<100 → Low z v d →
    x lane ((z : Rat)^k*v) b → event z x lane k d v b

/-- Exact arithmetic outcome, retaining the successful continuation. -/
def Landings (z : Int) (x : Live) (a b : Int) : Prop :=
  ∃ k : Int, 0<k ∧ Drop (a+b).toNat k.toNat ∧ x .pay ((z : Rat)^k) 1

end Planar.Sieve.Calendar
