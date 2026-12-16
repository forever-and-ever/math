import MatrixMortality.ReturnSweep

/-!
# Expansion of the periodic zero word

One seven-place stripe suffices. The prefix calculation uses the
geometric repetition, including the exceptional last exponent.
-/

namespace MatrixMortality.ReturnHinge

open ReturnSpelling

variable {q x y : ℚ} {s : Place q} {g : Dial q} {T B m : ℕ}

/-- Coefficients before repetition. -/
def stripe (i : ℕ) :=
  delay 0 (power 0) i + delay 1 (power (-1)) i + delay 2 (power (-2)) i +
  delay 3 (power (-3)) i + delay 4 (power (-4)) i + delay 5 (power (-5)) i +
  delay 6 (power (-4)) i

private theorem stripes : ∀ i : Fin 37, origin i = stripe i + delay 7 origin i := by
  decide +kernel

/-- Physical zero word without its infinite tail. -/
def block (g : Dial q) :=
  q^0*g.v^(0:ℤ) + q^1*g.v^(-1:ℤ) + q^2*g.v^(-2:ℤ) + q^3*g.v^(-3:ℤ) +
    q^4*g.v^(-4:ℤ) + q^5*g.v^(-5:ℤ) + q^6*g.v^(-4:ℤ)

theorem Dial.Fit.block (f : g.Fit s) : g.zero = ReturnHinge.block g + q^7*g.zero := by
  have den : 1-q^7 ≠ 0 := by linarith [Odd.pow_neg (by decide : Odd 7) f.sign]
  have v := f.vneg.ne
  have step : (1-q^7)*g.zero = ReturnHinge.block g := by
    rw [Dial.zero,mul_div_cancel₀ _ den]
    norm_num [ReturnHinge.block,Dial.u,zpow_neg]
    field_simp
  linear_combination step

theorem Tape.block (a : Tape g s T) (f : g.Fit s) :
    Film s (14*reel T 5) 37 (ReturnHinge.block g) stripe := by
  have term (i : ℕ) (e : ℤ) (le : e.natAbs ≤ 5) :=
    (a.power_film f le).shift f.small i (show 37 ≤ i+37 by omega)
  have ab := (term 0 0 (by decide)).add (term 1 (-1) (by decide))
  have cd := (ab.add (term 2 (-2) (by decide))).add (term 3 (-3) (by decide))
  have ef := (cd.add (term 4 (-4) (by decide))).add (term 5 (-5) (by decide))
  exact (ef.add (term 6 (-4) (by decide))).relax (by omega)

private theorem repeat_block (f : g.Fit s)
    (h : Film s B 37 (block g) stripe) (bound : m ≤ 37) :
    Film s (cascade (4*B) m) m g.zero origin := by
  induction m with
  | zero =>
    have unit : Reads s 1 (1-q^7) 1 := by
      have tail := (Reads.tail (s := s) 7).lower (show 1 ≤ 7 by decide)
      exact (Reads.one.sub tail).alter (by ring)
    have eq : g.zero = block g*(1-q^7)⁻¹ := by
      rw [← div_eq_mul_inv,eq_div_iff unit.unit.1]
      linear_combination f.block
    have inv : Cap (1-q^7)⁻¹ 1 := by
      have large : 1 ≤ 1-q^7 := by linarith [Odd.pow_neg (by decide : Odd 7) f.sign]
      rw [Cap,abs_of_pos (inv_pos.mpr (by linarith))]
      exact inv_le_one_of_one_le₀ large
    rw [eq]
    exact .endAt _ (s.ring.mul_mem h.integral unit.unit.2)
      ((Cap.mul (h.total f.small) inv).relax (by rw [cascade]; push_cast; linarith))
  | succ n ih =>
    have high := (ih (by omega)).shift f.small 7 (show n+1 ≤ 7+n by omega)
    have val := (h.lower f.small bound).add high
    rw [← f.block] at val
    refine (val.change (r := origin) ?_).relax ?_
    · intro j hj
      exact (stripes ⟨j,by omega⟩).symm
    · rw [cascade]
      omega

/-- Bound for the unmodified digit background. -/
def ground (T : ℕ) := cascade (4*(14*reel T 5)) 37

theorem Tape.zero (a : Tape g s T) (f : g.Fit s) :
    Film s (ground T) 37 g.zero origin :=
  repeat_block f (a.block f) le_rfl

end MatrixMortality.ReturnHinge
