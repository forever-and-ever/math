import MatrixMortality.VolleyChain
import MatrixMortality.CuspMixed

/-!
# A fixed bottom row with two growing factors

The matrix family is supplied by forward words. One factor of
the determinant will be cancelled at the output, while the
other controls its mark. The exponents can already be restricted
to a subprogression by raising both bases to a common power.
-/

namespace MatrixMortality.Volley

open Cusp ModularGroup PowerSlice Transit PrimitiveResidue
open scoped Matrix

variable {ι : Type*} {X : ι → Letter} {g : Gear}

/-- The lower row is (cb,D), and b is the part at the outgoing
primes. The determinant of shot h is u K^h times v H^h. -/
structure Row (g : Gear) (X : ι → Letter) where
  /-- Slope of the bottom row after removing b. -/
  c : ℕ
  /-- Fixed part of the stationary denominator. -/
  b : ℕ
  /-- Constant bottom-right entry. -/
  D : ℤ
  /-- Base of the cancelled power. -/
  H : ℕ
  /-- Clear the rational leading coefficient of the upper row. -/
  m : ℤ
  cpos : 0 < (c : ℤ)
  bpos : 0 < (b : ℤ)
  mpos : 0 < m
  hpos : 0 < (H : ℤ)
  cdiv : (c : ℤ) ∣ g.L
  bdiv : (b : ℤ) ∣ g.L
  split : IsCoprime (c : ℤ) (b : ℤ)
  free : IsCoprime g.v.val (c : ℤ)
  hup : (H : ℤ) ≡ 1 [ZMOD (c : ℤ)]
  kup : (g.K : ℤ) ≡ 1 [ZMOD (b : ℤ)]
  spend : (b : ℤ) ∣ H
  turn : ∀ n : ℕ, IsCoprime (n : ℤ) (g.L : ℤ) → IsCoprime (H : ℤ) (n : ℤ)
  input : g.v.val*g.δ ≡ D [ZMOD (c : ℤ)]
  output : D*g.δ ≡ g.u.val [ZMOD (b : ℤ)]
  cost : g.cost = m*g.u.val
  translation : Spells X (T : Letter)
  family : ∀ h : ℕ, 0 < h → ∃ A B : ℤ, (b : ℤ) ∣ A ∧ m*A ≤ -(g.K : ℤ)^h ∧
    A*D - B*(c*b : ℤ) = g.u.val*(g.K : ℤ)^h*(g.v.val*(H : ℤ)^h) ∧
    Spells X !![A, B; (c*b : ℤ), D]

namespace Row

variable (f : Row g X) {r s h : ℕ} {x y e p q w : ℤ}

/-- The required congruence at the outgoing primes. -/
def Slot (r : ℕ) (p : ℤ) : Prop :=
  (f.c : ℤ)*p ≡ -(f.D*r) [ZMOD (f.b : ℤ)]

/-- The remaining numerator residue at a clean parameter. -/
def Mark (r : ℕ) (p x : ℤ) : Prop :=
  (f.c : ℤ)*p ≡ g.v.val*x [ZMOD (r : ℤ)]

/-- The entire prescribed congruence class is reachable. -/
def Stock (src : Column) (r : ℕ) (x : ℤ) : Prop :=
  ∀ p : ℤ, f.Slot r p → f.Mark r p x → Path X src ![p, (f.b : ℤ)*r]

theorem complete (here : g.Live r) (one : f.Slot r p) (two : f.Slot r w)
    (first : f.Mark r p x) (last : f.Mark r w x) :
    p ≡ w [ZMOD (f.b : ℤ)*r] := by
  have br := (here.unit.of_isCoprime_of_dvd_right f.bdiv).symm
  have cr := (here.unit.of_isCoprime_of_dvd_right f.cdiv).symm
  exact merge br (cancelMod f.split (Int.ModEq.trans one (Int.ModEq.symm two)))
    (cancelMod cr (Int.ModEq.trans first (Int.ModEq.symm last)))

theorem translate (here : g.Live r) (le : p ≤ w) (eq : p ≡ w [ZMOD (f.b : ℤ)*r]) :
    Path X ![p, (f.b : ℤ)*r] ![w, (f.b : ℤ)*r] := by
  obtain ⟨t, ht⟩ := Int.modEq_iff_add_fac.mp eq
  have pos := mul_pos f.bpos (Int.natCast_pos.mpr here.pos)
  have nonneg : 0 ≤ t := by
    by_contra neg
    have := mul_neg_of_pos_of_neg pos (show t < 0 by omega)
    omega
  have power := coe_T_zpow (t.toNat : ℤ)
  rw [zpow_natCast, Matrix.SpecialLinearGroup.coe_pow] at power
  have image : ((T : Letter)^t.toNat) *ᵥ ![p, (f.b : ℤ)*r] = ![w, (f.b : ℤ)*r] := by
    rw [power, Int.toNat_of_nonneg nonneg, ht]
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  rw [← image]
  exact (f.translation.pow _).act _

/-- Solve the bottom entry, fixing both input residues. -/
theorem load (shot : g.Shot r x s y e) (hp : 0 < h) (step : r.totient ∣ h) :
    ∃ p : ℤ, g.v.val*(f.H : ℤ)^h*(e*s) = (f.c : ℤ)*p+f.D*r ∧
      f.Slot r p ∧ f.Mark r p x := by
  have fill : g.v.val*(f.H : ℤ)^h*(e*s) ≡ f.D*r [ZMOD (f.c : ℤ)] := by
    have eq := ((f.hup.pow h).mul (shot.tag.of_dvd f.cdiv)).mul_left g.v.val
    rw [mul_assoc]
    refine eq.trans ?_
    simpa only [one_pow, one_mul, ← mul_assoc] using f.input.mul_right (r : ℤ)
  obtain ⟨p, eq⟩ := Int.modEq_iff_add_fac.mp fill.symm
  have row : g.v.val*(f.H : ℤ)^h*(e*s) = (f.c : ℤ)*p+f.D*r := by rw [eq, add_comm]
  have clear := Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    (f.spend.trans (dvd_pow_self (f.H : ℤ) hp.ne')) g.v.val) (e*s : ℤ))
  have mark := ((period (f.turn _ shot.here.unit) step).mul shot.aim).mul_left g.v.val
  refine ⟨p, row, ?_, ?_⟩
  · unfold Slot
    simpa only [row, add_sub_cancel_right, zero_sub] using
      clear.sub (Int.ModEq.refl (n := (f.b : ℤ)) (f.D*r))
  · unfold Mark
    simpa [← mul_assoc g.v.val ((f.H : ℤ)^h), row] using mark

private theorem scaledPath {A : Letter} {u v : Column} {d : ℤ} (spell : Spells X A)
    (dn : d ≠ 0) (eq : A *ᵥ u = d • v) : Path X u v := by
  obtain ⟨w, i, j, hi, hj, spelled⟩ := spell
  refine ⟨w, i, j*d, hi, mul_ne_zero hj dn, ?_⟩
  rw [← Matrix.smul_mulVec, spelled, Matrix.smul_mulVec, eq, smul_smul]

theorem shoot (hp : 0 < h) (dir : e*e = 1)
    (row : g.v.val*(f.H : ℤ)^h*(e*s) = (f.c : ℤ)*p+f.D*r) :
    ∃ z A : ℤ, Path X ![p, (f.b : ℤ)*r] ![z, (f.b : ℤ)*s] ∧
      (f.b : ℤ) ∣ A ∧ f.m*A ≤ -(g.K : ℤ)^h ∧
      (f.c : ℤ)*z = A*s - e*(g.u.val*r)*(g.K : ℤ)^h := by
  obtain ⟨A, B, spend, low, det, spell⟩ := f.family h hp
  let t := g.v.val*(f.H : ℤ)^h
  let a := A*p+B*(f.b*r : ℤ)
  have key : (f.c : ℤ)*a = t*(e*A*s-g.u.val*(g.K : ℤ)^h*r) := by
    unfold a t
    linear_combination -A * row - (r : ℤ) * det
  have hc : IsCoprime (f.H : ℤ) (f.c : ℤ) :=
    coprimeOfMod f.hup.symm isCoprime_one_left
  have free : IsCoprime t (f.c : ℤ) := f.free.mul_left hc.pow_left
  have nz := mul_ne_zero g.v.positive.ne' (pow_ne_zero h f.hpos.ne')
  have en := left_ne_zero_of_mul (dir ▸ one_ne_zero)
  obtain ⟨u, hu⟩ := free.dvd_of_dvd_mul_left (show t ∣ (f.c : ℤ)*a from ⟨_, key⟩)
  have top : (f.c : ℤ)*u = e*A*s-g.u.val*(g.K : ℤ)^h*r := by
    refine mul_left_cancel₀ (show t ≠ 0 from nz) ?_
    rw [mul_left_comm, ← hu, key]
  refine ⟨e*u, A, scaledPath spell (d := t*e) (mul_ne_zero nz en) ?_, spend, low, ?_⟩
  · funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · change a = t*e*(e*u)
      rw [hu, mul_assoc t, ← mul_assoc e e, dir, one_mul]
    · unfold t
      linear_combination -(f.b : ℤ) * row
  · rw [mul_left_comm, top]
    linear_combination A*s * dir

end Row

end MatrixMortality.Volley
