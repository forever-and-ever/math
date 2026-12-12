import Planar.Base

/-! # The two proportional exits -/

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
  | three => 8

end Ratio
end Planar.Shuttle
