import MatrixMortality.ReturnMisfire

/-!
# Exact windows behind a misplaced reflection

Multiply the claimed correction by the observed discrepancy. The
thirteen-place product includes the free integer digit symbolically.
-/

namespace MatrixMortality.ReturnHinge

open ReturnSpelling

/-- Preimage correction after the short prefix, divided by q⁶. -/
def shortFix (d : ℤ) := row [-2,-2,0,0,0,0,0,2*d-2,4*d-3,2*d+3,-6,-12,0]

/-- Preimage correction after the long prefix, divided by q⁶. -/
def longFix := row [-2,0,-10,-2]

/-- Numerator common to the short divisions. -/
def smallNum := row [-4,0,0,0,0,0,0,0,-20]

private theorem short_mul (d : ℤ) :
    ∀ i : Fin 13, smallNum i = blend (earlyRow d) (shortFix d) i := by
  intro i
  fin_cases i <;> norm_num [smallNum,earlyRow,shortFix,row,spike,blend,skip] <;> ring

private theorem short_cap {d : ℤ} {T D : ℕ} (hd : d.natAbs ≤ D) :
    ∀ i : Fin 13, (shortFix d i).natAbs ≤ stock T D+1024 := by
  have limit : 4*D ≤ stock T D := by unfold stock initial; omega
  intro i
  fin_cases i <;> norm_num [shortFix,row] <;> omega

private theorem short_image (d : ℤ) :
    ∀ i : Fin 19, crestRow i + delay 6 (shortFix d) i = row (short d) i := by
  intro i
  fin_cases i <;> norm_num [crestRow,shortFix,row,delay,short] <;> ring

variable {q x : ℚ} {s : Place q} {g : Dial q} {T D : ℕ} {e d : ℤ}

private theorem correction (nz : x ≠ 0) :
    -(lever g e*weight g) = gap g e (1+(g.device.delta-x))*(-weight g/x) := by
  rw [gap,show 1+g.device.delta-(1+(g.device.delta-x))=x by ring]
  field_simp

private theorem restore (g : Dial q) (x : ℚ) :
    g.t+g.d*(1-1/x) = g.t+g.d + q^6*(-weight g/x) := by
  rw [weight_eq]
  ring

namespace Glass

theorem numerator (a : Glass g s T D) (e : ℤ) (le : (e-3).natAbs ≤ 8) :
    Pane s (stock T D) 5 13 (-(lever g e*weight g))
      (fun i => -blend (blend (ReturnSpelling.power (e-3)) weightRow) weightRow i) := by
  have v := (a.power _ le).lower a.fit.small (show 13 ≤ 37 by decide)
  have w := v.mul a.width a.fit.small (by decide)
  have prod := (w.mul a.width a.fit.small (by decide)).next (k := 5) (by decide)
  exact prod.film.neg

theorem short_window (a : Glass g s T D) (hd : d.natAbs ≤ D) (nz : x ≠ 0)
    (germ : Pane s (stock T D) 22 13 (gap g (-5) (1+(g.device.delta-x))) (earlyRow d))
    (sharp : |q| * mass (stock T D) 22 ≤ 1/4) :
    Pane s (stock T D) 27 19 (g.t+g.d*(1-1/x)) (row (short d)) := by
  have num := (a.numerator (-5) (by decide)).change (r := smallNum) (by decide +kernel)
  rw [correction nz] at num
  have head : (earlyRow d 0).natAbs = 2 := by simp [earlyRow,spike,row]
  have fix := germ.quotient num a.fit.small (by decide) sharp head
    (short_cap hd) (short_mul d)
  have term := fix.shift a.fit.small 6 (show 19 ≤ 6+13 by decide)
  rw [restore]
  exact ((a.pole.add term).next (k := 27) (by decide)).change (short_image d)

theorem long_window (a : Glass g s T D) (nz : x ≠ 0)
    (germ : Pane s (stock T D) 22 4 (gap g (-2) (1+(g.device.delta-x))) (lateRow 0))
    (sharp : |q| * mass (stock T D) 22 ≤ 1/4) :
    Pane s (stock T D) 27 10 (g.t+g.d*(1-1/x)) (row long) := by
  have num := ((a.numerator (-2) (by decide)).lower a.fit.small
    (show 4 ≤ 13 by decide)).change (r := row [4]) (by decide +kernel)
  rw [correction nz] at num
  have bound : ∀ i : Fin 4, (longFix i).natAbs ≤ stock T D+1024 := by
    intro i
    have low : (longFix i).natAbs ≤ 10 := (by decide : ∀ j : Fin 4,
      (longFix j).natAbs ≤ 10) i
    omega
  have fix := germ.quotient num a.fit.small (by decide) sharp (by decide) bound
    (by decide +kernel)
  have term := fix.shift a.fit.small 6 (show 10 ≤ 6+4 by decide)
  have pole := a.pole.lower a.fit.small (show 10 ≤ 19 by decide)
  rw [restore]
  exact ((pole.add term).next (k := 27) (by decide)).change (by decide +kernel)

end Glass
end MatrixMortality.ReturnHinge
