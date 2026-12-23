import MatrixMortality.DigitLift

/-!
# An expanding point loop supplies inverse matrices

Insert an affine loop into a return through infinity. Each lap
divides the return slope by the loop slope. The same two counts
in opposite orders then give translations of opposite signs.
-/

namespace MatrixMortality.LoopReturn

open TorsionFold CongruenceBlindOrbit
open scoped Matrix

local notation "Plate" => Square₂ ℚ

/-- Dilation about a finite centre. -/
def dilate (t z : ℚ) : Plate := !![t,(1-t)*z; 0,1]

/-- Send b to infinity and infinity to a, with determinant d. -/
def send (a b d : ℚ) : Plate := !![a,-(a*b+d); 1,-b]

/-- Slope for i doublings and j cuts. -/
def slope (i j : ℕ) : ℚ := 2^i / 3^j

variable {z γ β h t : ℚ} {G : Set Plate} {i j r s : ℕ}

private theorem laps (t z : ℚ) (n : ℕ) : dilate t z ^ n = dilate (t^n) z := by
  induction n with
  | zero =>
    ext a b
    fin_cases a <;> fin_cases b <;> simp [dilate]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [dilate]
    ring

private theorem combined (r s i j n : ℕ) :
    slope (r+i*n) (s+j*n) = slope r s * slope i j^n := by
  simp only [slope, pow_add, pow_mul, div_pow, div_mul_div_comm]

/-- Every inserted lap multiplies the ratio of the lower-right to
the upper-left coefficient by its own slope. -/
theorem inside (γ z β h : ℚ) (r s i j n : ℕ) :
    send γ z h * (dilate (slope i j) z ^ n * send z β (h*slope r s)) =
      let t := slope (r+i*n) (s+j*n)
      (-h) • !![1,t*γ-β; 0,t] := by
  rw [laps, combined]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [send, dilate] <;> ring

private theorem finish (u v : ℕ) (β γ : ℚ) :
    let t := slope u v
    let W : Plate := !![1,t*γ-β; 0,t]
    let B := dilate (1/3) (-1/2)
    let D := dilate 2 0
    B^v * D^u * W = t • upperShear (t*γ-β-(1-(1/3)^v)/2) ∧
    D^u * B^v * W = t • upperShear (t*γ-β-t*((3:ℚ)^v-1)/2) := by
  dsimp only
  rw [laps, laps, one_div, inv_pow]
  constructor
  all_goals
    ext a b
    fin_cases a <;> fin_cases b <;> simp [slope, upperShear, dilate]
    all_goals field_simp
    all_goals ring

private theorem signs (pos : 0 < γ) (big : 1 < t) (clear : (β+1)/γ < t)
    {v : ℕ} (far : 2*(γ+|β|)+1 < 3^v) :
    0 < t*γ-β-(1-(1/3:ℚ)^v)/2 ∧ t*γ-β-t*((3:ℚ)^v-1)/2 < 0 := by
  constructor
  · linarith only [(div_lt_iff₀ pos).mp clear, show 0 < (1/3:ℚ)^v by positivity]
  · have cost := mul_le_mul_of_nonneg_right big.le (abs_nonneg β)
    have step := mul_lt_mul_of_pos_left far (by linarith only [big] : 0 < t)
    linarith only [neg_le_abs β, cost, step]

private theorem wait (β γ : ℚ) (r s : ℕ) (grow : 1 < slope i j)
    (pay : 0 < j) :
    ∃ n : ℕ, let t := slope (r+i*n) (s+j*n)
             1 < t ∧ (β+1)/γ < t ∧ 2*(γ+|β|)+1 < 3^(s+j*n) := by
  have init : 0 < slope r s := by unfold slope; positivity
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max 1 ((β+1)/γ) / slope r s) grow
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2*(γ+|β|)+1) (by norm_num : (1:ℚ) < 3)
  let n := max k m
  have lo := hk.trans_le (pow_le_pow_right₀ grow.le (show k ≤ n from le_max_left _ _))
  rw [div_lt_iff₀ init, mul_comm, max_lt_iff] at lo
  have high : m ≤ s+j*n :=
    (le_max_right k m).trans ((Nat.le_mul_of_pos_left n pay).trans (Nat.le_add_left _ _))
  exact ⟨n, by rw [combined]; exact ⟨lo.1, lo.2, hm.trans_le
    (pow_le_pow_right₀ (by norm_num) high)⟩⟩

/-- A point loop and two connecting words suffice. The determinant
ratio of the connectors is normalized by an initial number of laps. -/
theorem signed_shifts (double : dilate 2 0 ∈ words G)
    (cut : dilate (1/3) (-1/2) ∈ words G)
    (first : send z β (h*slope r s) ∈ words G) (last : send γ z h ∈ words G)
    (repeatable : dilate (slope i j) z ∈ words G) (nz : h ≠ 0)
    (pos : 0 < γ) (grow : 1 < slope i j) (pay : 0 < j) :
    ∃ x y : ℚ, 0 < x ∧ y < 0 ∧ upperShear x ∈ words G ∧ upperShear y ∈ words G := by
  obtain ⟨n, big, clear, far⟩ := wait β γ r s grow pay
  obtain ⟨lo, hi⟩ := signs pos big clear far
  have whole := (words G).mul_mem last
    ((words G).mul_mem ((words G).pow_mem repeatable n) first)
  rw [inside] at whole
  have back := scale (neg_ne_zero.mpr nz) whole
  have p := (words G).pow_mem double (r+i*n)
  have q := (words G).pow_mem cut (s+j*n)
  have left := (words G).mul_mem ((words G).mul_mem q p) back
  have right := (words G).mul_mem ((words G).mul_mem p q) back
  rw [(finish _ _ β γ).1] at left
  rw [(finish _ _ β γ).2] at right
  have unit : slope (r+i*n) (s+j*n) ≠ 0 := by unfold slope; positivity
  exact ⟨_, _, lo, hi, scale unit left, scale unit right⟩

end MatrixMortality.LoopReturn
