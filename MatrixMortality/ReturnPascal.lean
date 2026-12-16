import MatrixMortality.ReturnTurn
import Mathlib.Tactic.IntervalCases

/-!
# Pascal's rule for all signed exponents

The sparse table has only four nonconstant binomial orders. Its
recurrence is obtained by clearing the factor one minus q⁷ rather
than dividing formal power series.
-/

namespace MatrixMortality.ReturnHinge

open ReturnSpelling

/-- Prepend k zero coefficients. -/
def delay (k : ℕ) (p : Jet) : Jet := fun i => if k ≤ i then p (i-k) else 0

private def pair (e : ℤ) := e*(e-1)/2
private def triple (e : ℤ) := pair e*(e-2)/3
private def quad (e : ℤ) := triple e*(e-3)/4

private theorem pair_add (e : ℤ) : pair (e+1) = pair e + e := by
  unfold pair
  rw [show (e+1)*(e+1-1) = e*(e-1)+e*2 by ring,Int.add_mul_ediv_right _ _ (by decide)]

private theorem pair_full (e : ℤ) : 2*pair e = e*(e-1) := by
  refine walkInt (P := fun i => 2*pair i = i*(i-1)) (by decide) ?_ e
  intro i
  rw [pair_add]
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

private theorem triple_add (e : ℤ) : triple (e+1) = triple e + pair e := by
  have eq : pair (e+1)*(e+1-2) = pair e*(e-2)+pair e*3 := by
    rw [pair_add]
    linear_combination -pair_full e
  unfold triple
  rw [eq,Int.add_mul_ediv_right _ _ (by decide)]

private theorem triple_full (e : ℤ) : 3*triple e = pair e*(e-2) := by
  refine walkInt (P := fun i => 3*triple i = pair i*(i-2)) (by decide) ?_ e
  intro i
  rw [triple_add,pair_add]
  constructor
  · intro h
    linear_combination h + pair_full i
  · intro h
    linear_combination h - pair_full i

private theorem quad_add (e : ℤ) : quad (e+1) = quad e + triple e := by
  have eq : triple (e+1)*(e+1-3) = triple e*(e-3)+triple e*4 := by
    rw [triple_add]
    linear_combination -triple_full e
  unfold quad
  rw [eq,Int.add_mul_ediv_right _ _ (by decide)]

private def coefficient (e : ℤ) (i : ℕ) :=
  turn e * match i with
    | 0 => 1
    | 8 | 15 | 22 | 29 | 36 => -e
    | 16 => pair e
    | 23 => 2*pair e
    | 30 => 3*pair e
    | 24 => -triple e
    | 31 => -3*triple e
    | 32 => quad e
    | _ => 0

private theorem coefficient_eq (e : ℤ) (i : ℕ) : power e i = coefficient e i := by
  unfold power coefficient turn quad triple pair
  split <;> rfl

/-- The three-shift recurrence, at the precision used in the census. -/
theorem pascal (e : ℤ) (i : ℕ) (hi : i < 37) :
    power (e+1) i + power e i =
      delay 7 (fun j => power (e+1) j + power e j) i + delay 8 (power e) i := by
  interval_cases i <;>
    norm_num [delay,coefficient_eq,coefficient,turn_next,quad_add,triple_add,pair_add] <;> ring

end MatrixMortality.ReturnHinge
