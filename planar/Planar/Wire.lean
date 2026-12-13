import Planar.Spelling

/-! # Packing streams in the physical base -/

namespace Planar.Sieve
open Mortality Tape
noncomputable section

/-- Evaluate a finite string, low digit first. -/
def digits : List Int → R
  | [] => 0
  | d::ds => d+grain*digits ds

theorem digits_append (xs ys : List Int) :
    digits (xs++ys)=digits xs+grain^xs.length*digits ys := by
  induction xs with
  | nil => simp [digits]
  | cons x xs ih =>
    rw [List.cons_append,digits,ih,digits,List.length_cons,pow_succ']
    ring

/-- All positive powers of the physical base are negligible on the real side. -/
theorem faint {n : Nat} (h : 0<n) : 1000000000*grain^n ≤ 1 := by
  linarith only [grain_tiny,short_power h]

theorem grain_small : 1000000000*grain ≤ 1 := by linarith only [grain_tiny]

end
end Planar.Sieve
