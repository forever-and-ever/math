import Planar.Base

/-! # Outcomes at the paid exit -/

namespace Planar.Shuttle

/-- U and V, named for the numerator of the physical contraction. -/
inductive Ratio
  | two | three
  deriving DecidableEq

namespace Ratio

/-- Denominator in the computing direction. -/
def num : Ratio → Nat
  | two => 2
  | three => 3

/-- Numerator in the computing direction. -/
def den : Ratio → Nat
  | two => 3
  | three => 4

end Ratio

/-- A paid contraction. Each unit of the division has even length. -/
inductive Drop (u v : Nat) : Prop
  | trade (r : Ratio) (bill : r.den*v=r.num*u) (mark : v%(2*r.num)=0)

end Planar.Shuttle
