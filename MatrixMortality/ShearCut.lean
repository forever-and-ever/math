import MatrixMortality.ShearTurn

/-!
# Collisions in rational shears

The two shears are fixed by reflection in the anti-diagonal. An equal-diagonal word
starting and ending in different letters therefore collides with its reversal. The
second part cuts a general collision from both ends; it does not assume a reversal.
-/

namespace MatrixMortality.ShearCut

open CongruenceBlindOrbit
open scoped Matrix

/-- The two shear generators at step t. -/
def shear (t : ℚ) (letter : Bool) : Square₂ ℚ :=
  if letter then lowerShear t else upperShear t

/-- Two words starting with opposite letters and giving the same matrix. -/
def Collision (t : ℚ) : Prop :=
  ∃ u v : List Bool,
    ((false :: u).map (shear t)).prod = ((true :: v).map (shear t)).prod

open ShearTurn (flip_mul)

local notation "mirror" => ShearTurn.flip

private theorem reverse (t : ℚ) (w : List Bool) :
    (w.reverse.map (shear t)).prod = mirror (w.map (shear t)).prod := by
  induction w with
  | nil =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ShearTurn.flip]
  | cons x w ih =>
    have fixed : mirror (shear t x) = shear t x := by cases x <;> rfl
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one, ih, flip_mul, fixed]

private def turn (t : ℚ) (run : ℕ × ℕ) : Square₂ ℚ :=
  lowerShear (run.1*t) * upperShear (run.2*t)

private theorem turns (t : ℚ) (runs : List (ℕ × ℕ)) :
    ∃ w : List Bool, (w.map (shear t)).prod = (runs.map (turn t)).prod := by
  induction runs with
  | nil => exact ⟨[], rfl⟩
  | cons run runs ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨(List.replicate run.1 true ++ List.replicate run.2 false) ++ w, ?_⟩
    simp [List.map_replicate, List.prod_replicate, hw, shear, lowerShear_pow,
      upperShear_pow, turn, mul_assoc]

private def close (t : ℚ) (runs : List (ℕ × ℕ)) : Square₂ ℚ :=
  upperShear t * (runs.map (turn t)).prod * lowerShear t

private theorem collide (t : ℚ) (runs : List (ℕ × ℕ))
    (diag : close t runs 0 0 = close t runs 1 1) : Collision t := by
  obtain ⟨w, hw⟩ := turns t runs
  have fixed : close t runs = mirror (close t runs) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ShearTurn.flip, diag]
  have value : (((false :: w) ++ [true]).map (shear t)).prod = close t runs := by
    simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, hw]
    rfl
  refine ⟨w ++ [true], w.reverse ++ [false], ?_⟩
  have rev := reverse t ((false :: w) ++ [true])
  rw [value, ← fixed] at rev
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil] at rev
  exact value.trans rev.symm

theorem fourteen : Collision (14/19) :=
  collide _ [(2,9),(4,160771),(175658427904,42447045),(167929395,1297)] (by decide +kernel)

theorem fifteen : Collision (15/19) :=
  collide _ [(6,6944177),(1900,114),(48,6)] (by decide +kernel)

theorem sixteen : Collision (16/19) :=
  collide _ [(4,722),(21370,33)] (by decide +kernel)

theorem ten : Collision (10/11) :=
  collide _ [(7,102882801),(12450814211,760),(1,37)] (by decide +kernel)

/-- A shear run followed by a coordinate swap. -/
def digit (t a : ℚ) : Square₂ ℚ := !![t*a, 1; 1, 0]

/-- Inverse of a single digit. -/
def strip (t a : ℚ) : Square₂ ℚ := !![0, 1; 1, -(t*a)]

/-- Offset from the pole after a unit run. -/
def offset (t a : ℚ) : ℚ := (1-t^2)*a-1

/-- Coefficient of the next run at the two-run cut. -/
def gap (t a c : ℚ) : ℚ := 1+t^2*(a+c-(1-t^2)*a*c)

/-- Top left entry of the three-run cut in units of t. -/
def key (t a c d : ℚ) : ℚ := gap t a c*d-offset t a

/-- Change of frame from prefixes (1,c) to (1,a), starting with opposite shears. -/
def cross (t a c : ℚ) : Square₂ ℚ :=
  !![t*offset t c, 1-t^2; gap t a c, -(t*offset t a)]

/-- Change of frame after one more run on each side. -/
def cut (t a c b d : ℚ) : Square₂ ℚ := strip t b * cross t a c * digit t d

variable {t a c b d r w z e : ℚ}

theorem prefixes (t a c : ℚ) :
    strip t a * strip t 1 * !![0, 1; 1, 0] * digit t 1 * digit t c = cross t a c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [strip, digit, cross, offset, gap, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem top (t a c b d : ℚ) : cut t a c b d 0 0 = t*key t a c d := by
  simp [cut, strip, cross, digit, key, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem bottom (t a c b d : ℚ) : cut t a c b d 1 1 = -(t*key t c a b) := by
  simp [cut, strip, cross, digit, key, gap, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem side (t a c b d : ℚ) : cut t a c b d 0 1 = gap t a c := by
  simp [cut, strip, cross, digit, Matrix.mul_apply, Fin.sum_univ_two]

private theorem area (t a c b d : ℚ) :
    gap t a c * cut t a c b d 1 0 + t^2*key t a c d*key t c a b = 1 := by
  simp [cut, strip, cross, digit, key, gap, offset, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Five runs on each side. -/
theorem odd (nz : t ≠ 0) (matchCut : cut t a c b d = (cross t r w)ᵀ) :
    gap t a c = gap t r w ∧ key t a c d = offset t w ∧ key t c a b = offset t r := by
  refine ⟨?_, mul_left_cancel₀ nz ?_, mul_left_cancel₀ nz ?_⟩
  · rw [← side t a c b d, matchCut]
    rfl
  · rw [← top t a c b d, matchCut]
    rfl
  · refine neg_injective ?_
    rw [← bottom t a c b d, matchCut]
    rfl

/-- Six runs on each side. A missing middle pair can be represented by two zeros. -/
theorem even (nz : t ≠ 0) (matchCut : cut t a c b d = (cut t r w e z)ᵀ) :
    key t a c d = key t r w z ∧ key t c a b = key t w r e ∧
    gap t a c * gap t r w + t^2*key t a c d*key t c a b = 1 := by
  refine ⟨mul_left_cancel₀ nz ?_, mul_left_cancel₀ nz ?_, ?_⟩
  · rw [← top t a c b d, matchCut, Matrix.transpose_apply, top]
  · refine neg_injective ?_
    rw [← bottom t a c b d, matchCut, Matrix.transpose_apply, bottom]
  · have eq := area t a c b d
    rw [matchCut, Matrix.transpose_apply, side] at eq
    exact eq

/-! At 10/11 the keys have denominator 121². -/

/-- Scaled gap between second digits. -/
def width (a c : ℤ) : ℤ := 14641 + 100 * (121 * (a+c) - 21*a*c)

/-- Scaled offset at the same denominator. -/
def fee (a : ℤ) : ℤ := 121 * (21*a-121)

/-- Scaled key at the cut. -/
def lock (a c d : ℤ) : ℤ := width a c*d - fee a

private theorem five {a c : ℤ} (large : 175 ≤ a) (low : 5 ≤ c)
    (pos : 0 < width a c) : c = 5 := by
  by_contra ne
  have six : 6 ≤ c := by omega
  have product := mul_nonneg (sub_nonneg.mpr large) (sub_nonneg.mpr six)
  unfold width at pos
  linarith only [large, six, product, pos]

private theorem squeeze {a b : ℤ} (large : 600 ≤ a) (pos : 0 < width a 5)
    (area : 121 * (width a 5 * width a 5 - 121^4) +
      100 * lock a 5 1 * lock 5 a b = 0) : False := by
  have square := sq_nonneg (a-600)
  have neg : lock a 5 1 < 0 := by
    unfold lock width fee
    linarith only [large]
  have slope : lock a 5 1 * width 5 a < 0 :=
    mul_neg_of_neg_of_pos neg (by simpa [width, mul_comm, add_comm, mul_left_comm] using pos)
  rcases le_or_gt b 2 with small | big
  · have diff := mul_nonneg_of_nonpos_of_nonpos slope.le (sub_nonpos.mpr small)
    unfold lock width fee at area diff
    linarith only [square, large, area, diff]
  · have diff := mul_nonpos_of_nonpos_of_nonneg slope.le (sub_nonneg.mpr (show 3 ≤ b by omega))
    unfold lock width fee at area diff
    linarith only [square, large, area, diff]

/-- The second digit is bounded even when a middle run has no a priori bound.
The first alternative is an odd cut; the second is an even cut. -/
theorem cap {a c b d r w z : ℤ} (lc : 5 ≤ c) (lw : 5 ≤ w)
    (pos : 0 < width a c) (other : 0 < width r w) (nz : 0 ≤ z)
    (near : c = 5 → d = 1) (far : w = 5 → z = 1)
    (matchCut : lock a c d = fee w ∨
      (lock a c d = lock r w z ∧ 121 * (width a c * width r w - 121^4) +
        100 * lock a c d * lock c a b = 0)) : a < 600 := by
  by_contra! large
  have low := five (by omega : 175 ≤ a) lc pos
  have first := near low
  subst c d
  rcases matchCut with oddCut | ⟨same, eq⟩
  · unfold lock width fee at oddCut
    linarith only [oddCut, large, lw]
  · have lower : -fee r ≤ lock a 5 1 := by
      rw [same]
      unfold lock
      linarith only [mul_nonneg other.le nz]
    have high : 175 ≤ r := by
      unfold lock fee width at lower
      linarith only [lower, large]
    have last := five high lw other
    have one := far last
    subst w z
    have equal : r = a := by
      unfold lock width fee at same
      linarith only [same]
    subst r
    exact squeeze large pos eq

end MatrixMortality.ShearCut
