import MatrixMortality.VolleyBridge

/-!
# A shifted reciprocal with a two-step return

Under the Pell equation a(a+bt) = b²+1, the reversed cycle gives
a multiplier b⁴ behind the reciprocal. This supplies the matrix
family in the bridge, not an affine letter in the monoid.
-/

namespace MatrixMortality.Volley

open PowerSlice Transit Cusp PrimitiveResidue ModularGroup
open scoped Matrix

/-- The projectivity x ↦ −1/(x+a/b). -/
def shifted (a b : ℕ) : Letter := !![0, -(b : ℤ); b, a]

/-- The return has t translations between its two reciprocal letters. -/
structure Pell where
  /-- Numerator of the shift. -/
  a : ℕ
  /-- Denominator of the shift. -/
  b : ℕ
  /-- Internal translation count. -/
  t : ℕ
  pos : 0 < a
  grows : 1 < b
  loop : a*(a+b*t) = b^2+1

variable {ι : Type*} {X : ι → Letter} {n : ℕ}

/-- Translation by n in an integer chart. -/
def upper (n : ℕ) : Letter := !![1, (n : ℤ); 0, 1]

theorem additive (pos : Spells X (T : Letter)) (n : ℕ) : Spells X (upper n) := by
  have power := coe_T_zpow (n : ℤ)
  rw [zpow_natCast, Matrix.SpecialLinearGroup.coe_pow] at power
  unfold upper
  rw [← power]
  exact pos.pow n

namespace Pell

variable (f : Pell)

theorem live : 0 < f.b := lt_trans Nat.one_pos f.grows

theorem loopInt : (f.a : ℤ)*(f.a+f.b*f.t : ℤ) = (f.b : ℤ)^2+1 := by
  exact_mod_cast f.loop

theorem apart : IsCoprime (f.a : ℤ) (f.b : ℤ) := by
  refine ⟨f.a+f.b*f.t, -(f.b : ℤ), ?_⟩
  linear_combination f.loopInt

/-- In matrix order, the word read backwards around the loop. -/
def reverse : Letter :=
  shifted f.a f.b * upper f.t * shifted f.a f.b * upper (f.a*f.b)

/-- Affine step visible after the reciprocal. -/
def lift : Letter :=
  !![(f.b : ℤ)^4, -(f.b : ℤ)*(f.a+f.b*f.t : ℤ); 0, 1]

theorem reversal : shifted f.a f.b * f.reverse = f.lift * shifted f.a f.b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shifted, reverse, lift, upper, Matrix.mul_apply, Fin.sum_univ_two]
  · ring
  · linear_combination -(f.b : ℤ)^3 * f.loopInt
  · linear_combination (f.b : ℤ) * f.loopInt
  · linear_combination ((f.a : ℤ)*(f.b : ℤ)^2 + f.a) * f.loopInt

theorem iterate (h : ℕ) :
    shifted f.a f.b * f.reverse^h = f.lift^h * shifted f.a f.b := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, f.reversal, ← mul_assoc, ← pow_succ]

theorem spread (h : ℕ) (hp : 0 < h) :
    ∃ d : ℤ, ((f.b : ℤ)^4)^h ≤ (f.b : ℤ)^4*d ∧
      f.lift^h = !![((f.b : ℤ)^4)^h, -d; 0, 1] := by
  have ht : (1 : ℤ) ≤ (f.b : ℤ)*(f.a+f.b*f.t : ℤ) := by
    have bp := f.live
    have ap := f.pos
    have strong : 0 < (f.b : ℤ)*(f.a+f.b*f.t : ℤ) := by positivity
    omega
  have kp : 0 < (f.b : ℤ)^4 := pow_pos (Int.natCast_pos.mpr f.live) _
  induction h, hp using Nat.le_induction with
  | base =>
    refine ⟨(f.b : ℤ)*(f.a+f.b*f.t : ℤ), ?_, ?_⟩
    · rw [pow_one]
      exact le_mul_of_one_le_right kp.le ht
    · simp only [pow_one, lift, neg_mul]
  | succ h hp ih =>
    obtain ⟨d, large, eq⟩ := ih
    let y := (f.b : ℤ)^4*d + (f.b : ℤ)*(f.a+f.b*f.t : ℤ)
    refine ⟨y, ?_, ?_⟩
    · rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (show ((f.b : ℤ)^4)^h ≤ y by unfold y; omega) kp.le
    · rw [pow_succ', eq]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [lift, Matrix.mul_apply, Fin.sum_univ_two, y] <;> ring

/-- Choose a lift of a which is odd as well as coprime to b. -/
theorem oddTag :
    ∃ δ : ℕ, IsCoprime (δ : ℤ) ((4 : ℤ)*f.b) ∧ (δ : ℤ) ≡ f.a [ZMOD (f.b : ℤ)] := by
  obtain ⟨δ, high, prime, eq, -⟩ := splitPrime f.live (by decide : 0 < 1)
    (by simpa using (isCoprime_one_right (x := (f.b : ℤ)))) f.apart
    (x := f.a) (y := 1) isCoprime_one_left (4*f.b)
  have unit := (primeAvoids (x := 4*f.b) prime (by have := f.live; omega) (by omega)).symm
  exact ⟨δ, unit, eq⟩

/-- Construct the full fixed-row hypothesis from the two forward spellings. -/
theorem armed (pos : Spells X (T : Letter)) (letter : Spells X (shifted f.a f.b)) :
    ∃ (g : Gear) (row : Row g X), g.L = 4*f.b ∧ row.b = 1 := by
  obtain ⟨δ, unit, tag⟩ := f.oddTag
  let L := 4*f.b
  have level : 0 < L := Nat.mul_pos (by decide) f.live
  have support (n : ℕ) (cop : IsCoprime (n : ℤ) (L : ℤ)) : IsCoprime (f.b : ℤ) (n : ℤ) :=
    (cop.of_isCoprime_of_dvd_right (by unfold L; rw [Nat.cast_mul]; exact dvd_mul_left ..)).symm
  have growth : 1 < f.b^4 := one_lt_pow₀ f.grows (by decide)
  have bp := Int.natCast_pos.mpr f.live
  let g : Gear := {
    L := L
    pos := level
    four := dvd_mul_right ..
    δ := δ
    unit := by simpa [L] using unit
    K := f.b^4
    grows := growth
    clean := fun n cop => by rw [Nat.cast_pow]; exact (support n cop).pow_left
    u := ⟨f.b, bp, support⟩
    v := Weight.one L
    cost := (f.b : ℤ)^4*(f.b : ℤ)^2
    nonneg := by positivity
  }
  have spell : Spells X f.reverse :=
    ((letter.mul (additive pos f.t)).mul letter).mul (additive pos _)
  have ready (h : ℕ) (hp : 0 < h) :
      ∃ A B : ℤ, (1 : ℤ) ∣ A ∧ (f.b : ℤ)^4*A ≤ -((f.b : ℤ)^4)^h ∧
        A*f.a - B*(f.b : ℤ) = (f.b : ℤ)^2*((f.b : ℤ)^4)^h ∧
        Spells X !![A, B; (f.b : ℤ), f.a] := by
    obtain ⟨d, large, eq⟩ := f.spread h hp
    have fact : Spells X (f.lift^h * shifted f.a f.b) := f.iterate h ▸ letter.mul (spell.pow h)
    let A := -d*(f.b : ℤ)
    let B := -((f.b : ℤ)^4)^h*f.b-d*f.a
    refine ⟨A, B, one_dvd _, ?_, by unfold A B; ring, ?_⟩
    · have more := le_mul_of_one_le_right ((pow_pos (pow_pos bp 4) h).le.trans large) bp
      unfold A
      rw [← mul_assoc, mul_neg, neg_mul]
      exact neg_le_neg (large.trans more)
    · rw [eq] at fact
      convert fact using 1
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, B, Matrix.mul_apply, shifted, Fin.sum_univ_two]
      ring
  have family : ∀ h : ℕ, 0 < h → ∃ A B : ℤ, ((1 : ℕ) : ℤ) ∣ A ∧
      (f.b : ℤ)^4*A ≤ -(g.K : ℤ)^h ∧ A*f.a - B*(f.b*(1 : ℕ) : ℤ) =
        g.u.val*(g.K : ℤ)^h*(g.v.val*((1 : ℕ) : ℤ)^h) ∧
      Spells X !![A, B; (f.b*(1 : ℕ) : ℤ), f.a] := by
    simpa [g, Weight.val, Weight.one] using ready
  have hpos := pow_pos bp 4
  have trivial (x y : ℤ) : x ≡ y [ZMOD ((1 : ℕ) : ℤ)] := Int.modEq_iff_dvd.mpr (by simp)
  let row : Row g X := {
    c := f.b, b := 1, D := f.a, H := 1, m := (f.b : ℤ)^4
    cpos := bp, bpos := by decide, mpos := hpos, hpos := by decide
    cdiv := by change (f.b : ℤ) ∣ (L : ℤ); simp [L]
    bdiv := by simp
    split := by rw [Nat.cast_one]; exact isCoprime_one_right
    free := by simp [g, Weight.val, Weight.one, isCoprime_one_left]
    hup := by simp
    kup := trivial _ _
    spend := by simp
    turn := fun _ _ => by rw [Nat.cast_one]; exact isCoprime_one_left
    input := by simpa [g, Weight.val, Weight.one] using tag
    output := trivial _ _
    cost := rfl
    translation := pos
    family := family
  }
  exact ⟨g, row, rfl, rfl⟩

end Pell

end MatrixMortality.Volley
