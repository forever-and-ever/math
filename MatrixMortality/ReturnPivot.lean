import MatrixMortality.ReturnGlass

/-!
# The center, width and pole at preimage precision

The gate is a projective observation of the reflected input. Subtract
the observation at its asymptote before removing the sixth power.
-/

namespace MatrixMortality.ReturnHinge

open ReturnSpelling

/-- Width after removal of the radix power. -/
def weight {q : ℚ} (g : Dial q) := (g.v^2-g.v)*g.gain

/-- Gate parameter at which the reflected preimage has a pole. -/
def crest {q : ℚ} (g : Dial q) := g.t+g.d*(1+g.device.delta)

/-- Coefficients of the width without the sixth power. -/
def weightRow := row [2,0,0,0,0,0,0,0,-3]

/-- The endpoint and the asymptote agree to this precision. -/
def crestRow := row [1,-1,1,-1,1,-1,3,1,-7,6,-5,4,-3,0,-4,-13,26,-19,13]

variable {q : ℚ} {s : Place q} {g : Dial q} {T D : ℕ}

theorem weight_eq (g : Dial q) : g.d = q^6*weight g := by rw [Dial.d,weight,mul_assoc]

namespace Glass

theorem width (a : Glass g s T D) :
    Pane s (stock T D) 3 13 (weight g) weightRow := by
  have small := a.fit.small
  have v := (a.power 1 (by decide)).lower small (show 13 ≤ 37 by decide)
  have v2 := (a.power 2 (by decide)).lower small (show 13 ≤ 37 by decide)
  rw [zpow_one] at v
  rw [show g.v^(2:ℤ)=g.v^2 by norm_num] at v2
  have product := (v2.sub v).mul (a.gain.lower small (show 13 ≤ 14 by decide))
    small (by decide)
  exact (product.next (k := 3) (by decide)).change (by decide +kernel)

private theorem center_scaled (a : Glass g s T D) :
    Pane s (stock T D) 2 19 (g.v^6*g.zero)
      (blend (ReturnSpelling.power 6) origin) := by
  have v := (a.power 6 (by decide)).lower a.fit.small (show 19 ≤ 37 by decide)
  rw [show g.v^(6:ℤ) = g.v^6 by norm_num] at v
  exact (v.mul (a.zero.lower a.fit.small (by decide)) a.fit.small (by decide)).next
    (by decide)

theorem pole (a : Glass g s T D) :
    Pane s (stock T D) 5 19 (g.t+g.d) crestRow := by
  have small := a.fit.small
  have v := (a.power 1 (by decide)).lower small (show 13 ≤ 37 by decide)
  have v2 := (a.power 2 (by decide)).lower small (show 13 ≤ 37 by decide)
  rw [zpow_one] at v
  rw [show g.v^(2:ℤ)=g.v^2 by norm_num] at v2
  have line := (v2.sub v).mul ((a.gain.sub a.base).lower small (show 13 ≤ 14 by decide))
    small (by decide)
  have result := a.center_scaled.add (line.shift small 6 (show 19 ≤ 6+13 by decide))
  rw [a.fit.center_formula,Dial.d,show g.v^6*g.zero-q^6*(g.v^2-g.v)*g.base+
    q^6*(g.v^2-g.v)*g.gain = g.v^6*g.zero+q^6*((g.v^2-g.v)*(g.gain-g.base)) by ring]
  exact (result.next (k := 5) (by decide)).change (by decide +kernel)

theorem crest_data (a : Glass g s T D) :
    Pane s (stock T D) 6 19 (crest g) crestRow := by
  have extra := a.width.mul (a.offset.lower a.fit.small (show 13 ≤ 14 by decide))
    a.fit.small (by decide)
  have term := extra.shift a.fit.small 6 (show 19 ≤ 6+13 by decide)
  rw [crest,mul_add,mul_one,← add_assoc]
  rw [← mul_assoc,← weight_eq] at term
  exact ((a.pole.add term).next (k := 6) (by decide)).change (by decide +kernel)

end Glass
end MatrixMortality.ReturnHinge
