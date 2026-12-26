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
The pole −D/C is integral at primes of the numerator and the
image A/C at primes of the denominator. -/
structure Frame where
  /-- Numerator of the radix. -/
  q : ℕ
  /-- Denominator of the radix. -/
  b : ℕ
  pos : 0 < b
  wide : b < q
  /-- Spacing of the offsets after the coordinate change. -/
  C : ℕ
  gap : 0 < C
  coprime : (q*b).Coprime C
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
  D : ℚ
  pole : Local b D
  /-- Determinant of the normalized gate. -/
  Δ : ℚ
  live : Δ ≠ 0

/-- Expansion per step. -/
def Frame.radix (f : Frame) : ℚ := f.q / (f.b : ℚ)

private theorem Frame.big (f : Frame) : 1 < f.radix := by
  have bp : 0 < (f.b : ℚ) := by exact_mod_cast f.pos
  exact (one_lt_div bp).mpr (by exact_mod_cast f.wide)

/-- In the y coordinate this acts by −Δ/(y+t). -/
def flip (Δ t : ℚ) : Plate := !![0,-Δ; 1,t]

variable {f : Frame} {G : Set Plate} {W : Plate} {x : ℚ}

/-- The x-coordinate map x ↦ (q/b)ⁿx−i, expressed in the y coordinate. -/
def tile (f : Frame) (n : ℕ) (i : ℚ) : Plate :=
  !![f.radix^n, (f.radix^n-1)*f.A - f.C*i; 0,1]

/-- The interval need only be filled at sufficiently large even exponents.
No factorization into individual digits is required. -/
structure Supply (f : Frame) (G : Set Plate) : Prop where
  blocks : ∀ᶠ e : ℕ in atTop, ∀ i : ℚ, (∃ j : ℤ, ((f.b:ℚ)^e)^2*i = j) →
    (f.radix^e)^2*f.low < i → i < (f.radix^e)^2*f.high →
    tile f (e+e) i ∈ words G
  gate : flip f.Δ (f.A+f.D) ∈ words G

/-- The shifted reciprocals in the auxiliary calculation. -/
def alphabet (f : Frame) : Set Plate :=
  {M | ∃ t : ℚ, Local (f.q*f.b) t ∧ M = flip f.Δ (f.A+f.D+f.C*t)}

/-- The scale acts trivially modulo the spacing. -/
def Ready (f : Frame) (e : ℕ) : Prop :=
  ∃ k : ℤ, (f.q:ℚ)^e - (f.b:ℚ)^e = f.C*k

private theorem ready (f : Frame) (n : ℕ) : ∃ e ≥ n, Ready f e := by
  have units := Nat.coprime_mul_iff_left.mp f.coprime
  have eq : f.b^(f.C.totient*n) ≡ f.q^(f.C.totient*n) [MOD f.C] :=
    by simpa only [pow_mul] using
      ((Nat.ModEq.pow_totient units.2).trans (Nat.ModEq.pow_totient units.1).symm).pow n
  obtain ⟨s, hs⟩ := Nat.modEq_iff_dvd.mp eq
  exact ⟨_, Nat.le_mul_of_pos_left n (Nat.totient_pos.mpr f.gap), s, by exact_mod_cast hs⟩

private theorem clear {q : ℕ} (h : Local q x) :
    ∀ᶠ e : ℕ in atTop, ∃ a : ℤ, (q:ℚ)^e*x = a := by
  obtain ⟨n, a, hn⟩ := h
  refine (eventually_ge_atTop n).mono ?_
  intro e he
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he
  exact ⟨q^k*a, by rw [pow_add, mul_comm _ ((q:ℚ)^k), mul_assoc, hn]; push_cast; rfl⟩

private theorem reverse {L : ℤ → Prop} {y : ℚ} {n : ℕ}
    (den : f.b = 1) (letters : ∀ i, L i → tile f 1 i ∈ words G)
    (path : Write f.q L x n y) : tile f n (f.q^n*y-x) ∈ words G := by
  have qp : 0 < f.q := f.pos.trans f.wide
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
        simp [tile, Frame.radix, den, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
      field_simp
      ring
    rw [product]
    exact (words G).mul_mem ih (letters _ hd)

/-- Individual digits with a solid interval supply all the required blocks. -/
theorem Supply.of_digits {L : ℤ → Prop} {N : ℕ} (den : f.b = 1)
    (solid : Solid f.q L f.low f.high N) (letters : ∀ i, L i → tile f 1 i ∈ words G)
    (gate : flip f.Δ (f.A+f.D) ∈ words G) : Supply f G := by
  refine ⟨?_, gate⟩
  refine (eventually_ge_atTop N).mono ?_
  rintro e he i ⟨j, hz⟩ lo hi
  have qp : 0 < f.q := f.pos.trans f.wide
  have eq : (f.q:ℚ)^(e+e)*(j/(f.q:ℚ)^(e+e))-0 = j := by
    rw [sub_zero, mul_div_cancel₀ _ (by positivity)]
  have ij : i = j := by simpa [den] using hz
  have path := solid _ (by omega : N ≤ e+e) _ _ _ eq
    (by simpa [pow_add, ← sq, Frame.radix, den, ij] using lo)
    (by simpa [pow_add, ← sq, Frame.radix, den, ij] using hi)
  have mem := reverse den letters path
  rwa [eq, ← ij] at mem

private theorem growth (f : Frame) {a : ℚ} (ha : 0 < a) (b c : ℚ) :
    ∀ᶠ e : ℕ in atTop, 0 < (f.radix^e)^2*a + f.radix^e*b + c := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((|c| - b)/a) f.big
  refine (eventually_ge_atTop n).mono ?_
  intro e he
  have high := (div_lt_iff₀ ha).mp (hn.trans_le (pow_le_pow_right₀ f.big.le he))
  have one : 1 ≤ f.radix^e := one_le_pow₀ f.big.le
  have gap := mul_lt_mul_of_pos_left high (zero_lt_one.trans_le one)
  have cost := mul_le_mul_of_nonneg_right one (abs_nonneg c)
  linarith only [gap, cost, neg_le_abs c]

private theorem window (f : Frame) (t : ℚ) :
    ∀ᶠ e : ℕ in atTop, let b := (f.radix^e)^2*f.A + f.radix^e*t + f.D
      f.C*((f.radix^e)^2*f.low + 2) < b ∧ b < f.C*((f.radix^e)^2*f.high - 2) := by
  refine ((growth f (sub_pos.mpr f.inside) t (f.D-2*f.C : ℚ)).and
    (growth f (sub_pos.mpr f.room) (-t) (-f.D-2*f.C : ℚ))).mono ?_
  rintro e ⟨left, right⟩
  exact ⟨by linarith only [left], by linarith only [right]⟩

private theorem lattice (f : Frame) (h : Local (f.q*f.b) x) :
    ∀ᶠ e : ℕ in atTop, Ready f e →
      ∃ j : ℤ, ((f.b:ℚ)^e)^2*((f.radix^e)^2*f.A + f.D - f.radix^e*(f.A+f.D+f.C*x)) =
        f.C*j := by
  have support : Local ((↑(f.q*f.b : ℕ)) : ℚ) x := by simpa using h
  refine (((clear f.num).and (clear f.pole)).and (clear support)).mono ?_
  rintro e ⟨⟨⟨a, ha⟩, ⟨d, hd⟩⟩, ⟨z, hz⟩⟩ ⟨k, hk⟩
  have bp : 0 < f.b := f.pos
  refine ⟨k*(a-d)-z, ?_⟩
  push_cast
  rw [← ha, ← hd, ← hz, Nat.cast_mul, mul_pow, Frame.radix, div_pow]
  field_simp
  linear_combination ((f.q:ℚ)^e*f.A-(f.b:ℚ)^e*f.D) * hk

/-- The address belongs to the grid with denominator b²ᵉ throughout
the indicated subsequence of exponents. -/
theorem address (f : Frame) (h : Local (f.q*f.b) x) :
    ∀ᶠ e : ℕ in atTop, Ready f e →
      ∃ i : ℚ, (∃ j : ℤ, ((f.b:ℚ)^e)^2*i = j) ∧
        (f.radix^e)^2*f.low < i ∧ i < (f.radix^e)^2*f.high ∧
        (f.radix^e)^2*f.A + f.D - f.C*i = f.radix^e*(f.A+f.D+f.C*x) := by
  refine ((lattice f h).and (window f (-(f.A+f.D+f.C*x)))).mono ?_
  rintro e ⟨grid, lo, hi⟩ good
  obtain ⟨j, hz⟩ := grid good
  have cp : 0 < (f.C:ℚ) := by exact_mod_cast f.gap
  let i := ((f.radix^e)^2*f.A + f.D - f.radix^e*(f.A+f.D+f.C*x))/f.C
  have cost : (f.C:ℚ)*i = (f.radix^e)^2*f.A + f.D - f.radix^e*(f.A+f.D+f.C*x) :=
    mul_div_cancel₀ _ cp.ne'
  refine ⟨i, ⟨j, ?_⟩, lt_of_mul_lt_mul_left ?_ cp.le, lt_of_mul_lt_mul_left ?_ cp.le, ?_⟩
  · exact mul_left_cancel₀ cp.ne' (by rw [mul_left_comm, cost, hz])
  · linarith only [cost, lo, cp]
  · linarith only [cost, hi, cp]
  · linarith only [cost]

/-- A diagonal matrix, used only for conjugation. -/
def zoom (E : ℚ) : Plate := !![E,0; 0,1]

private def shrink (f : Frame) (e : ℕ) (M : Plate) : Plate :=
  zoom (f.radix^e)⁻¹ * M * zoom (f.radix^e)

private theorem cancel (E : ℚ) (pos : E ≠ 0) : zoom E * zoom E⁻¹ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [zoom, Matrix.mul_apply, Fin.sum_univ_two, pos]

private theorem single (given : Supply f G) (h : Local (f.q*f.b) x) :
    ∀ᶠ e : ℕ in atTop, Ready f e →
      shrink f e (flip f.Δ (f.A+f.D+f.C*x)) ∈ words G := by
  have qp : 0 < f.radix := zero_lt_one.trans f.big
  refine ((address f h).and given.blocks).mono ?_
  rintro e ⟨hit, spell⟩ good
  obtain ⟨i, grid, lo, hi, cost⟩ := hit good
  have nz : f.radix^e ≠ 0 := by positivity
  have act : f.radix^e • shrink f e (flip f.Δ (f.A+f.D+f.C*x)) =
      flip f.Δ (f.A+f.D) * tile f (e+e) i := by
    ext k l
    fin_cases k <;> fin_cases l <;>
      simp [shrink, zoom, flip, tile, Matrix.mul_apply, Fin.sum_univ_two, pow_add, nz]
    linarith only [cost]
  exact scale nz (act.symm ▸ (words G).mul_mem given.gate
    (spell i grid lo hi))

/-- The same scale works for every letter of an arbitrary auxiliary word. -/
theorem simulation (given : Supply f G) (w : W ∈ Submonoid.closure (alphabet f)) :
    ∀ᶠ e : ℕ in atTop, Ready f e →
      zoom (f.radix^e)⁻¹ * W * zoom (f.radix^e) ∈ words G := by
  have qp : 0 < f.radix := zero_lt_one.trans f.big
  induction w using Submonoid.closure_induction with
  | mem M h =>
    obtain ⟨t, dy, rfl⟩ := h
    exact single given dy
  | one =>
    refine Eventually.of_forall fun e _ => ?_
    have nz : f.radix^e ≠ 0 := by positivity
    rw [mul_one, show zoom (f.radix^e)⁻¹ * zoom (f.radix^e) = 1 by
      simpa using cancel _ (inv_ne_zero nz)]
    exact (words G).one_mem
  | mul M N _ _ hm hn =>
    refine (hm.and hn).mono ?_
    rintro e ⟨m, n⟩ good
    have both := (words G).mul_mem (m good) (n good)
    rw [← mul_assoc, ← mul_assoc, mul_assoc _ (zoom (f.radix^e)),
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
      (d*f.radix^e) • upperShear
        ((f.radix^e)^2*f.A + f.radix^e*(u-(f.A+f.D)) + f.D - f.C*i) := by
  have qp : 0 < f.radix := zero_lt_one.trans f.big
  have nz : f.radix^e ≠ 0 := by positivity
  unfold shrink
  rw [mul_assoc _ (zoom (f.radix^e)), pull, ← mul_assoc _ (flip _ _),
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
    (((simulation given w).and given.blocks).and (window f (u-(f.A+f.D))))
  obtain ⟨e, ge, good⟩ := ready f n
  obtain ⟨⟨sim, spell⟩, lo, hi⟩ := hn e ge
  have qp : 0 < f.radix := zero_lt_one.trans f.big
  let r := (f.radix^e)^2*f.A + f.radix^e*(u-(f.A+f.D)) + f.D
  have spend (i : ℤ) (left : (f.radix^e)^2*f.low < i) (right : (i:ℚ) < (f.radix^e)^2*f.high) :
      upperShear (r - f.C*i) ∈ words G := by
    have aux : shrink f e W ∈ words G := sim good
    have grid : ∃ j : ℤ, ((f.b:ℚ)^e)^2*i = j := ⟨((f.b:ℤ)^e)^2*i, by push_cast; rfl⟩
    have joint := (words G).mul_mem (spell _ grid left right)
      ((words G).mul_mem aux given.gate)
    rw [payout hit] at joint
    exact scale (mul_ne_zero nz (by positivity)) joint
  have cp : 0 < (f.C:ℚ) := by exact_mod_cast f.gap
  let j := ⌊r/f.C⌋
  have lower : j*f.C ≤ r := (le_div_iff₀ cp).mp (Int.floor_le _)
  have upper : r < (j+1:ℚ)*f.C := (div_lt_iff₀ cp).mp (Int.lt_floor_add_one _)
  have left : (f.radix^e)^2*f.low < (j:ℚ)-1 :=
    lt_of_mul_lt_mul_left (by linarith only [lo, upper]) cp.le
  have right : (j:ℚ)+1 < (f.radix^e)^2*f.high :=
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
