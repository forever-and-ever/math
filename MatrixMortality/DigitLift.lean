import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import MatrixMortality.DigitWindow
import MatrixMortality.FourPeriod

/-!
# Simulating shifted reciprocals in a digit interval

Use the coordinate y = Cx − A. Any open interval filled by
sufficiently long digit blocks suffices. A common change of scale
cancels at the joins of a formal product. Its last block can then
be chosen on either side of the required translation.
-/

namespace MatrixMortality.DigitLift

open Filter TorsionFold CongruenceBlindOrbit DigitWindow
open scoped Matrix

local notation "Plate" => Square₂ ℚ

/-- Denominator supported on the primes of the base. -/
def Local (q x : ℚ) : Prop := ∃ n : ℕ, ∃ a : ℤ, q^n*x = a

/-- A rational whose denominator is a power of two. -/
abbrev Dyadic := Local 2

/-- The image of infinity lies in the open digit interval.
The pole −D/C is integral at the primes of the base. -/
structure Frame where
  /-- Radix of the available blocks. -/
  q : ℕ
  wide : 1 < q
  /-- Spacing of the offsets after the coordinate change. -/
  C : ℕ
  gap : 0 < C
  coprime : q.Coprime C
  /-- Scaled image of infinity, subtracted in the new coordinate. -/
  A : ℚ
  num : Local q A
  /-- Lower endpoint of the filled interval in the original coordinate. -/
  low : ℚ
  /-- Upper endpoint of the filled interval in the original coordinate. -/
  high : ℚ
  inside : C*low < A
  room : A < C*high
  /-- Negative of the original pole times the spacing. -/
  D : ℤ
  /-- Determinant of the normalized gate. -/
  Δ : ℚ
  live : Δ ≠ 0

/-- In the y coordinate this acts by −Δ/(y+t). -/
def flip (Δ t : ℚ) : Plate := !![0,-Δ; 1,t]

variable {f : Frame} {G : Set Plate} {W : Plate} {x : ℚ}

/-- The x-coordinate map x ↦ qⁿx−i, expressed in the y coordinate. -/
def tile (f : Frame) (n : ℕ) (i : ℚ) : Plate :=
  !![f.q^n, (f.q^n-1)*f.A - f.C*i; 0,1]

/-- The available digits and reciprocal. -/
structure Supply (f : Frame) (G : Set Plate) : Prop where
  digits : ∃ (L : ℤ → Prop) (N : ℕ), Solid f.q L f.low f.high N ∧
    ∀ i, L i → tile f 1 i ∈ words G
  gate : flip f.Δ (f.A+f.D) ∈ words G

/-- The shifted reciprocals in the auxiliary calculation. -/
def alphabet (f : Frame) : Set Plate :=
  {M | ∃ t : ℚ, Local f.q t ∧ M = flip f.Δ (f.A+f.D+f.C*t)}

/-- The scale acts trivially modulo the spacing. -/
def Ready (f : Frame) (e : ℕ) : Prop := ∃ k : ℤ, (f.q:ℚ)^e - 1 = f.C*k

private theorem ready (f : Frame) (n : ℕ) : ∃ e ≥ n, Ready f e := by
  have unit := (Nat.ModEq.pow_totient f.coprime).pow n
  have eq : f.q^(f.C.totient*n) ≡ 1 [MOD f.C] := by simpa [pow_mul] using unit
  have one : 1 ≤ f.q^(f.C.totient*n) := Nat.one_le_pow _ _ (by have := f.wide; omega)
  obtain ⟨s, hs⟩ := (Nat.modEq_iff_dvd' one).mp eq.symm
  refine ⟨_, Nat.le_mul_of_pos_left n (Nat.totient_pos.mpr f.gap), s, ?_⟩
  rw [sub_eq_iff_eq_add]
  exact_mod_cast (show f.q^(f.C.totient*n) = f.C*s+1 by omega)

private theorem clear {q : ℕ} (h : Local q x) :
    ∀ᶠ e : ℕ in atTop, ∃ a : ℤ, (q:ℚ)^e*x = a := by
  obtain ⟨n, a, hn⟩ := h
  refine (eventually_ge_atTop n).mono ?_
  intro e he
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he
  exact ⟨q^k*a, by rw [pow_add, mul_comm _ ((q:ℚ)^k), mul_assoc, hn]; push_cast; rfl⟩

private theorem reverse {L : ℤ → Prop} {y : ℚ} {n : ℕ}
    (letters : ∀ i, L i → tile f 1 i ∈ words G)
    (path : Write f.q L x n y) : tile f n (f.q^n*y-x) ∈ words G := by
  have qp : 0 < f.q := Nat.zero_lt_of_lt f.wide
  induction path with
  | empty =>
    rw [show tile f 0 ((f.q:ℚ)^0*x-x) = 1 by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [tile]]
    exact (words G).one_mem
  | @put m z d _ hd ih =>
    have product :
        tile f (m+1) (f.q^(m+1)*((z+d)/f.q)-x) =
          tile f m (f.q^m*z-x) * tile f 1 d := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [tile, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
      field_simp
      ring
    rw [product]
    exact (words G).mul_mem ih (letters _ hd)

private theorem blocks (given : Supply f G) :
    ∀ᶠ e : ℕ in atTop, ∀ i : ℤ,
      ((f.q:ℚ)^e)^2*f.low < i → (i:ℚ) < ((f.q:ℚ)^e)^2*f.high →
      tile f (e+e) i ∈ words G := by
  obtain ⟨L, N, solid, letters⟩ := given.digits
  refine (eventually_ge_atTop N).mono ?_
  intro e he i lo hi
  have qp : 0 < f.q := Nat.zero_lt_of_lt f.wide
  have eq : (f.q:ℚ)^(e+e)*(i/(f.q:ℚ)^(e+e))-0 = i := by
    rw [sub_zero, mul_div_cancel₀ _ (by positivity)]
  have path := solid _ (by omega : N ≤ e+e) _ _ _ eq
    (by rw [pow_add, ← sq]; exact lo) (by rw [pow_add, ← sq]; exact hi)
  have mem := reverse letters path
  rwa [eq] at mem

private theorem growth (f : Frame) {a : ℚ} (ha : 0 < a) (b c : ℚ) :
    ∀ᶠ e : ℕ in atTop, 0 < ((f.q:ℚ)^e)^2*a + f.q^e*b + c := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((|c| - b)/a)
  refine (eventually_ge_atTop n).mono ?_
  intro e he
  have step : (n:ℚ) < f.q^e :=
    by exact_mod_cast (he.trans_lt Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left f.wide e)
  have high := (div_lt_iff₀ ha).mp (hn.trans step)
  have pos : 0 < (f.q:ℚ)^e := lt_of_le_of_lt (by positivity) step
  have one : 1 ≤ (f.q:ℚ)^e := by
    exact_mod_cast (Nat.one_le_pow e _ (Nat.zero_lt_of_lt f.wide))
  have gap := mul_lt_mul_of_pos_left high pos
  have cost := mul_le_mul_of_nonneg_right one (abs_nonneg c)
  linarith only [gap, cost, neg_le_abs c]

private theorem window (f : Frame) (t : ℚ) :
    ∀ᶠ e : ℕ in atTop, let b := ((f.q:ℚ)^e)^2*f.A + f.q^e*t + f.D
      f.C*(((f.q:ℚ)^e)^2*f.low + 2) < b ∧ b < f.C*(((f.q:ℚ)^e)^2*f.high - 2) := by
  refine ((growth f (sub_pos.mpr f.inside) t (f.D-2*f.C : ℚ)).and
    (growth f (sub_pos.mpr f.room) (-t) (-f.D-2*f.C : ℚ))).mono ?_
  rintro e ⟨left, right⟩
  exact ⟨by linarith only [left], by linarith only [right]⟩

/-- Solve the exact address equation inside the available interval. -/
theorem address (f : Frame) (h : Local f.q x) :
    ∀ᶠ e : ℕ in atTop, Ready f e →
      ∃ i : ℤ, ((f.q:ℚ)^e)^2*f.low < i ∧ (i:ℚ) < ((f.q:ℚ)^e)^2*f.high ∧
        ((f.q:ℚ)^e)^2*f.A + f.D - f.C*i = f.q^e*(f.A+f.D+f.C*x) := by
  refine (((clear f.num).and (clear h)).and
    (window f (-(f.A+f.D+f.C*x)))).mono ?_
  rintro e ⟨⟨⟨a, ha⟩, ⟨z, hz⟩⟩, lo, hi⟩ ⟨k, hk⟩
  let j : ℤ := k*(a-f.D) - z
  have cost : ((f.q:ℚ)^e)^2*f.A + f.D - f.q^e*(f.A+f.D+f.C*x) = f.C*(j : ℚ) := by
    unfold j
    push_cast
    rw [← ha, ← hz]
    linear_combination ((f.q:ℚ)^e*f.A-f.D) * hk
  have cp : 0 < (f.C:ℚ) := by exact_mod_cast f.gap
  refine ⟨j, lt_of_mul_lt_mul_left ?_ cp.le, lt_of_mul_lt_mul_left ?_ cp.le, ?_⟩
  · linarith only [cost, lo, cp]
  · linarith only [cost, hi, cp]
  · linarith only [cost]

/-- A diagonal matrix, used only for conjugation. -/
def zoom (E : ℚ) : Plate := !![E,0; 0,1]

private def shrink (f : Frame) (e : ℕ) (M : Plate) : Plate :=
  zoom ((f.q:ℚ)^e)⁻¹ * M * zoom (f.q^e)

private theorem cancel (E : ℚ) (pos : E ≠ 0) : zoom E * zoom E⁻¹ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [zoom, Matrix.mul_apply, Fin.sum_univ_two, pos]

private theorem single (given : Supply f G) (h : Local f.q x) :
    ∀ᶠ e : ℕ in atTop, Ready f e →
      shrink f e (flip f.Δ (f.A+f.D+f.C*x)) ∈ words G := by
  have qp : 0 < f.q := Nat.zero_lt_of_lt f.wide
  refine ((address f h).and (blocks given)).mono ?_
  rintro e ⟨hit, spell⟩ good
  obtain ⟨i, lo, hi, cost⟩ := hit good
  have nz : (f.q:ℚ)^e ≠ 0 := by positivity
  have act : (f.q:ℚ)^e • shrink f e (flip f.Δ (f.A+f.D+f.C*x)) =
      flip f.Δ (f.A+f.D) * tile f (e+e) i := by
    ext k l
    fin_cases k <;> fin_cases l <;>
      simp [shrink, zoom, flip, tile, Matrix.mul_apply, Fin.sum_univ_two, pow_add, nz]
    linarith only [cost]
  exact scale nz (act.symm ▸ (words G).mul_mem given.gate
    (spell i lo hi))

/-- The same scale works for every letter of an arbitrary auxiliary word. -/
theorem simulation (given : Supply f G) (w : W ∈ Submonoid.closure (alphabet f)) :
    ∀ᶠ e : ℕ in atTop, Ready f e →
      zoom ((f.q:ℚ)^e)⁻¹ * W * zoom (f.q^e) ∈ words G := by
  have qp : 0 < f.q := Nat.zero_lt_of_lt f.wide
  induction w using Submonoid.closure_induction with
  | mem M h =>
    obtain ⟨t, dy, rfl⟩ := h
    exact single given dy
  | one =>
    refine Eventually.of_forall fun e _ => ?_
    have nz : (f.q:ℚ)^e ≠ 0 := by positivity
    rw [mul_one, show zoom ((f.q:ℚ)^e)⁻¹ * zoom (f.q^e) = 1 by
      simpa using cancel _ (inv_ne_zero nz)]
    exact (words G).one_mem
  | mul M N _ _ hm hn =>
    refine (hm.and hn).mono ?_
    rintro e ⟨m, n⟩ good
    have both := (words G).mul_mem (m good) (n good)
    rw [← mul_assoc, ← mul_assoc, mul_assoc _ (zoom ((f.q:ℚ)^e)),
      cancel _ (by positivity), mul_one, mul_assoc _ M] at both
    exact both

private theorem pull (E Δ t : ℚ) :
    zoom E * flip Δ t = flip Δ t * !![1,t*(1-E); 0,E] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [flip, zoom, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem payout {u d : ℚ} (hit : W * flip f.Δ (f.A+f.D) = d • upperShear u)
    (e : ℕ) (i : ℤ) :
    tile f (e+e) i * (shrink f e W * flip f.Δ (f.A+f.D)) =
      (d*(f.q:ℚ)^e) • upperShear
        (((f.q:ℚ)^e)^2*f.A + f.q^e*(u-(f.A+f.D)) + f.D - f.C*i) := by
  have qp : 0 < f.q := Nat.zero_lt_of_lt f.wide
  have nz : (f.q:ℚ)^e ≠ 0 := by positivity
  unfold shrink
  rw [mul_assoc _ (zoom ((f.q:ℚ)^e)), pull, ← mul_assoc _ (flip _ _),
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
    (((simulation given w).and (blocks given)).and (window f (u-(f.A+f.D))))
  obtain ⟨e, ge, good⟩ := ready f n
  obtain ⟨⟨sim, spell⟩, lo, hi⟩ := hn e ge
  have qp : 0 < f.q := Nat.zero_lt_of_lt f.wide
  let r := ((f.q:ℚ)^e)^2*f.A + f.q^e*(u-(f.A+f.D)) + f.D
  have spend (i : ℤ) (left : ((f.q:ℚ)^e)^2*f.low < i) (right : (i:ℚ) < ((f.q:ℚ)^e)^2*f.high) :
      upperShear (r - f.C*i) ∈ words G := by
    have aux : shrink f e W ∈ words G := sim good
    have joint := (words G).mul_mem (spell _ left right)
      ((words G).mul_mem aux given.gate)
    rw [payout hit] at joint
    exact scale (mul_ne_zero nz (by positivity)) joint
  have cp : 0 < (f.C:ℚ) := by exact_mod_cast f.gap
  let j := ⌊r/f.C⌋
  have lower : j*f.C ≤ r := (le_div_iff₀ cp).mp (Int.floor_le _)
  have upper : r < (j+1:ℚ)*f.C := (div_lt_iff₀ cp).mp (Int.lt_floor_add_one _)
  have left : ((f.q:ℚ)^e)^2*f.low < (j:ℚ)-1 :=
    lt_of_mul_lt_mul_left (by linarith only [lo, upper]) cp.le
  have right : (j:ℚ)+1 < ((f.q:ℚ)^e)^2*f.high :=
    lt_of_mul_lt_mul_left (by linarith only [hi, lower, cp]) cp.le
  refine ⟨_, _, ?_, ?_, spend (j-1) ?_ ?_, spend (j+1) ?_ ?_⟩
  · push_cast
    linarith only [lower, cp]
  · push_cast
    linarith only [upper]
  · push_cast
    exact left
  · push_cast
    linarith only [right]
  · push_cast
    linarith only [left]
  · push_cast
    exact right

end MatrixMortality.DigitLift
