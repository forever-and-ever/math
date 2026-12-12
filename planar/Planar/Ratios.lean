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

/-- Possible pairs of uncharged lengths. The mark is read on the
output length. The two surplus moves are excluded by the phase filters. -/
inductive Drop (u v : Nat) : Prop
  | trade (r : Ratio) (bill : r.den*v=r.num*u) (mark : v%7=r.num)
  | half (bill : 2*v=u) (mark : v%7=2)
  | level (bill : v=u) (mark : v%7=3)
end Planar.Shuttle
