import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import MatrixMortality.FourPeriod

/-!
# Simulating dyadic continued fractions by forward digits

Use the coordinate y = Cx − A. The maps 2x and 2x−1 double about
−A and C−A respectively. A return to the upper triangular group
for a formal alphabet of shifted reciprocals will make the original
positive monoid spell translations of both signs.
-/

namespace MatrixMortality.DigitLift

open Filter TorsionFold CongruenceBlindOrbit
open scoped Matrix

local notation "Plate" => Square₂ ℚ

/-- A rational whose denominator is a power of two. -/
def Dyadic (x : ℚ) : Prop := ∃ n : ℕ, ∃ a : ℤ, (2:ℚ)^n * x = a

/-- The image of infinity is inside the digit interval.
The pole in the x coordinate is −D/C, integral at two. -/
structure Frame where
  /-- Spacing between the doubling centers. -/
  C : ℕ
  odd : Odd C
  /-- Distance from the lower center to the image of infinity. -/
  A : ℚ
  num : Dyadic A
  inside : 0 < A
  room : A < C
  /-- Negative of the original pole times the spacing. -/
  D : ℤ
  /-- Determinant of the normalized gate. -/
  Δ : ℚ
  live : Δ ≠ 0

/-- In the y coordinate this acts by −Δ/(y+t). -/
def flip (Δ t : ℚ) : Plate := !![0,-Δ; 1,t]

variable {f : Frame} {G : Set Plate} {W : Plate} {x : ℚ}

/-- The three available positive words. -/
structure Supply (f : Frame) (G : Set Plate) : Prop where
  low : twice (-f.A) ∈ words G
  high : twice (f.C-f.A) ∈ words G
  gate : flip f.Δ (f.A+f.D) ∈ words G

/-- The allowed digits in the auxiliary calculation. -/
def alphabet (f : Frame) : Set Plate :=
  {M | ∃ t : ℚ, Dyadic t ∧ M = flip f.Δ (f.A+f.D+f.C*t)}

/-- The scale acts trivially modulo the odd spacing. -/
def Ready (C e : ℕ) : Prop := ∃ k : ℤ, (2:ℚ)^e - 1 = C*k

private theorem ready (f : Frame) (n : ℕ) : ∃ e ≥ n, Ready f.C e := by
  have cp : 0 < f.C := by have := f.odd; rw [Nat.odd_iff] at this; omega
  have unit := (Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr f.odd)).pow n
  have eq : 2^(f.C.totient*n) ≡ 1 [MOD f.C] := by simpa [pow_mul] using unit
  obtain ⟨s, hs⟩ := (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp eq.symm
  refine ⟨_, Nat.le_mul_of_pos_left n (Nat.totient_pos.mpr cp), s, ?_⟩
  rw [sub_eq_iff_eq_add]
  have cap : 1 ≤ 2^(f.C.totient*n) := Nat.one_le_two_pow
  exact_mod_cast (show 2^(f.C.totient*n) = f.C*s+1 by omega)

private theorem clear (h : Dyadic x) :
    ∀ᶠ e : ℕ in atTop, ∃ a : ℤ, (2:ℚ)^e * x = a := by
  obtain ⟨n, a, hn⟩ := h
  refine (eventually_ge_atTop n).mono ?_
  intro e he
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he
  exact ⟨2^k*a, by rw [pow_add, mul_comm _ ((2:ℚ)^k), mul_assoc, hn]; push_cast; rfl⟩

private theorem growth {a : ℚ} (ha : 0 < a) (b c : ℚ) :
    ∀ᶠ e : ℕ in atTop, 0 < ((2:ℚ)^e)^2*a + 2^e*b + c := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((|c| - b)/a)
  refine (eventually_ge_atTop n).mono ?_
  intro e he
  have step : (n : ℚ) < 2^e := by exact_mod_cast he.trans_lt Nat.lt_two_pow_self
  have high := (div_lt_iff₀ ha).mp (hn.trans step)
  have pos : 0 < (2:ℚ)^e := by positivity
  have one : 1 ≤ (2:ℚ)^e := by exact_mod_cast Nat.one_le_two_pow
  have gap := mul_lt_mul_of_pos_left high pos
  have cost := mul_le_mul_of_nonneg_right one (abs_nonneg c)
  linarith only [gap, cost, neg_le_abs c]

private theorem window (f : Frame) (t : ℚ) :
    ∀ᶠ e : ℕ in atTop, let b := ((2:ℚ)^e)^2*f.A + 2^e*t + f.D
      0 < b ∧ b < (((2:ℚ)^e)^2-1)*f.C := by
  refine ((growth f.inside t f.D).and
    (growth (sub_pos.mpr f.room) (-t) (-f.D-f.C : ℚ))).mono ?_
  rintro e ⟨left, right⟩
  exact ⟨left, by linarith only [right]⟩

/-- The required digit integer lies in the entire available range. -/
theorem address (f : Frame) (h : Dyadic x) :
    ∀ᶠ e : ℕ in atTop, Ready f.C e →
      ∃ i : ℕ, i < 2^(e+e) ∧
        ((2:ℚ)^e)^2*f.A + f.D - f.C*i = 2^e*(f.A+f.D+f.C*x) := by
  refine (((clear f.num).and (clear h)).and
    (window f (-(f.A+f.D+f.C*x)))).mono ?_
  rintro e ⟨⟨⟨a, ha⟩, ⟨z, hz⟩⟩, lo, hi⟩ ⟨k, hk⟩
  let j : ℤ := k*(a-f.D) - z
  have cost : ((2:ℚ)^e)^2*f.A + 2^e*(-(f.A+f.D+f.C*x)) + f.D = f.C*(j : ℚ) := by
    unfold j
    push_cast
    rw [← ha, ← hz]
    linear_combination ((2:ℚ)^e*f.A-f.D) * hk
  have cp := f.inside.trans f.room
  have jp : 0 < j := by
    have : 0 < (j : ℚ) := pos_of_mul_pos_right (cost ▸ lo) cp.le
    exact_mod_cast this
  have val : (j.toNat : ℚ) = j := by exact_mod_cast Int.toNat_of_nonneg jp.le
  refine ⟨j.toNat, ?_, ?_⟩
  · have upper : (j : ℚ) < ((2:ℚ)^e)^2 - 1 :=
      lt_of_mul_lt_mul_left (by rw [← cost]; exact hi.trans_eq (mul_comm _ _)) cp.le
    have bound : (j.toNat : ℚ) < (2:ℚ)^(e+e) := by
      rw [val, pow_add, ← sq]
      linarith only [upper]
    exact_mod_cast bound
  · rw [val]
    linarith only [cost]

/-- A diagonal matrix, used only for conjugation. -/
def zoom (E : ℚ) : Plate := !![E,0; 0,1]

private def shrink (e : ℕ) (M : Plate) : Plate :=
  zoom ((2:ℚ)^e)⁻¹ * M * zoom (2^e)

private theorem cancel (E : ℚ) (pos : E ≠ 0) : zoom E * zoom E⁻¹ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [zoom, Matrix.mul_apply, Fin.sum_univ_two, pos]

private theorem single (given : Supply f G) (h : Dyadic x) :
    ∀ᶠ e : ℕ in atTop, Ready f.C e →
      shrink e (flip f.Δ (f.A+f.D+f.C*x)) ∈ words G := by
  refine (address f h).mono ?_
  intro e hit good
  obtain ⟨i, bound, cost⟩ := hit good
  have nz : (2:ℚ)^e ≠ 0 := by positivity
  have act : (2:ℚ)^e • shrink e (flip f.Δ (f.A+f.D+f.C*x)) =
      flip f.Δ (f.A+f.D) * tile (-f.A) (f.C-f.A) (e+e) i := by
    ext k l
    fin_cases k <;> fin_cases l <;>
      simp [shrink, zoom, flip, tile, Matrix.mul_apply, Fin.sum_univ_two, pow_add]
    linarith only [cost]
  exact scale nz (act.symm ▸ (words G).mul_mem given.gate
    (tiles given.low given.high (e+e) i bound))

/-- The same scale works for every letter of an arbitrary auxiliary word. -/
theorem simulation (given : Supply f G) (w : W ∈ Submonoid.closure (alphabet f)) :
    ∀ᶠ e : ℕ in atTop, Ready f.C e →
      zoom ((2:ℚ)^e)⁻¹ * W * zoom (2^e) ∈ words G := by
  induction w using Submonoid.closure_induction with
  | mem M h =>
    obtain ⟨t, dy, rfl⟩ := h
    exact single given dy
  | one =>
    refine Eventually.of_forall fun e _ => ?_
    have nz : (2:ℚ)^e ≠ 0 := by positivity
    rw [mul_one, show zoom ((2:ℚ)^e)⁻¹ * zoom (2^e) = 1 by
      simpa using cancel _ (inv_ne_zero nz)]
    exact (words G).one_mem
  | mul M N _ _ hm hn =>
    refine (hm.and hn).mono ?_
    rintro e ⟨m, n⟩ good
    have both := (words G).mul_mem (m good) (n good)
    rw [← mul_assoc, ← mul_assoc, mul_assoc _ (zoom ((2:ℚ)^e)),
      cancel _ (by positivity), mul_one, mul_assoc _ M] at both
    exact both

private theorem pull (E Δ t : ℚ) :
    zoom E * flip Δ t = flip Δ t * !![1,t*(1-E); 0,E] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [flip, zoom, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem payout {u d : ℚ} (hit : W * flip f.Δ (f.A+f.D) = d • upperShear u)
    (e i : ℕ) :
    tile (-f.A) (f.C-f.A) (e+e) i * (shrink e W * flip f.Δ (f.A+f.D)) =
      (d*(2:ℚ)^e) • upperShear
        (((2:ℚ)^e)^2*f.A + 2^e*(u-(f.A+f.D)) + f.D - f.C*i) := by
  have nz : (2:ℚ)^e ≠ 0 := by positivity
  unfold shrink
  rw [mul_assoc _ (zoom ((2:ℚ)^e)), pull, ← mul_assoc _ (flip _ _),
    mul_assoc _ W, hit, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [zoom, tile, upperShear, pow_add]
  field_simp
  ring

/-- A single triangular return supplies a forward translation of each sign.
The auxiliary word has a mandatory unshifted rightmost reciprocal. -/
theorem signed_shifts (given : Supply f G) (w : W ∈ Submonoid.closure (alphabet f))
    {u d : ℚ} (nz : d ≠ 0) (hit : W * flip f.Δ (f.A+f.D) = d • upperShear u) :
    ∃ r s : ℚ, 0 < r ∧ s < 0 ∧ upperShear r ∈ words G ∧ upperShear s ∈ words G := by
  obtain ⟨n, hn⟩ := eventually_atTop.1
    ((simulation given w).and (window f (u-(f.A+f.D))))
  obtain ⟨e, ge, good⟩ := ready f n
  obtain ⟨sim, lo, hi⟩ := hn e ge
  let r := ((2:ℚ)^e)^2*f.A + 2^e*(u-(f.A+f.D)) + f.D
  have spend (i : ℕ) (bound : i < 2^(e+e)) : upperShear (r - f.C*i) ∈ words G := by
    have aux : shrink e W ∈ words G := sim good
    have joint := (words G).mul_mem (tiles given.low given.high _ i bound)
      ((words G).mul_mem aux given.gate)
    rw [payout hit] at joint
    exact scale (mul_ne_zero nz (by positivity)) joint
  let m := 2^(e+e)-1
  have size : (m : ℚ) = ((2:ℚ)^e)^2-1 := by
    unfold m
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, pow_add]
    norm_num [sq]
  have full : m < 2^(e+e) := Nat.sub_lt (by positivity) Nat.one_pos
  refine ⟨r, r - f.C*m, lo, sub_neg.mpr ?_, ?_, spend m full⟩
  · rw [size]
    exact hi.trans_eq (mul_comm _ _)
  · simpa using spend 0 (by positivity)

end MatrixMortality.DigitLift
