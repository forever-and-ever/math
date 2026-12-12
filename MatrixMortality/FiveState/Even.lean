import MatrixMortality.FiveState.Plane

/-!
# What an all-b passage can do

Changing the guessed value postcomposes the passage with a homothety. A
trace-zero product gives the inverse needed to extract that homothety as
an actual word, up to scale.
-/

namespace MatrixMortality.FiveState

open scoped Matrix

/-- The affine map of slope z fixing 1−a, in homogeneous coordinates. -/
def dilate (a z : ℚ) : Plane := !![z, (1-a)*(1-z); 0, 1]

theorem dilate_mul (a x y : ℚ) : dilate a x * dilate a y = dilate a (x*y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dilate, Matrix.mul_apply, Fin.sum_univ_succ]
  ring

theorem dilate_pow (a z : ℚ) (n : ℕ) : dilate a z ^ n = dilate a (z^n) := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [dilate]
  | succ n ih => rw [pow_succ, ih, dilate_mul, pow_succ]

private theorem trace_zero_sq (A : Plane) (tr : A 0 0 + A 1 1 = 0) :
    A * A = (-A.det) • 1 := by
  have last : A 1 1 = -A 0 0 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.det_fin_two, last] <;> ring

private theorem extract {α : Type*} {f : α → Plane} {A H : Plane}
    (base : Plays f A) (changed : Plays f (H * A))
    (tr : A 0 0 + A 1 1 = 0) (det : A.det ≠ 0) : Plays f H := by
  have pair := changed.mul base
  rw [Matrix.mul_assoc, trace_zero_sq A tr, Matrix.mul_smul, Matrix.mul_one] at pair
  exact pair.cancel (neg_ne_zero.mpr det)

namespace Radix

open RationalBlock

variable (c : Radix)

/-- All-b passage at output place a and place ratio ρ. -/
def blank (a ρ g : ℚ) : Plane :=
  !![1 - g/c.s - (1-ρ)/c.D, (1-a)*ρ; -(1-ρ)/c.D, ρ]

/-- The hypothetical guessed value at which the passage would be singular. -/
def level (a ρ : ℚ) := c.s * (1 - a*(1-ρ)/c.D : ℚ)

/-- The hypothetical guessed value at which the passage has trace zero. -/
def pivot (ρ : ℚ) := c.s * (1 + ρ - (1-ρ)/c.D : ℚ)

theorem change_blank (a ρ g z : ℚ) :
    c.blank a ρ (c.level a ρ + z*(g - c.level a ρ)) =
      dilate a z * c.blank a ρ g := by
  have := c.sQ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blank, level, dilate, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    field_simp <;> ring

theorem blank_regular {a ρ g : ℚ} (pos : 0 < ρ) (high : c.level a ρ < g) :
    (c.blank a ρ g).det ≠ 0 := by
  have := c.sQ
  have det : (c.blank a ρ g).det = ρ * ((c.level a ρ - g) / c.s) := by
    simp [blank, level, Matrix.det_fin_two]
    field_simp
    ring
  rw [det]
  exact mul_ne_zero pos.ne' (div_ne_zero (sub_ne_zero.mpr high.ne) this.ne')

/-- An available postcomposition X can move a trace-zero bid into range.
The product A(g)X then inverts itself, independently of the changed bid. -/
theorem harvest {body : List TagLetter} {a ρ g z : ℚ} {X : Plane}
    (base : Plays (c.moves body) (c.blank a ρ g))
    (changed : Plays (c.moves body) (c.blank a ρ (c.level a ρ + z*(g - c.level a ρ))))
    (aux : Plays (c.moves body) X)
    (tr : (c.blank a ρ g * X) 0 0 + (c.blank a ρ g * X) 1 1 = 0)
    (pos : 0 < ρ) (high : c.level a ρ < g) (det : X.det ≠ 0) :
    Plays (c.moves body) (dilate a z) := by
  have shifted := changed.mul aux
  rw [c.change_blank, Matrix.mul_assoc] at shifted
  exact extract (base.mul aux) shifted tr (by
    rw [Matrix.det_mul]; exact mul_ne_zero (c.blank_regular pos high) det)

private theorem as_blank {body : List TagLetter} {w : List ℕ} {a ρ g : ℚ}
    (value : c.charge w = g / c.s)
    (zero : c.letters (stream body w) = 0)
    (place : c.r ^ (stream body w).length = a)
    (ratio : c.R ^ w.length = ρ*a) (pos : a ≠ 0) :
    c.action body w = c.blank a ρ g := by
  have := c.dQ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [action, passage, input, bill, value, zero, place, ratio, pos, blank] <;>
    field_simp
  ring

private theorem even_head (n : ℕ) (even : Even n) : head (c.B + n) = .b :=
  if_pos (Nat.even_iff.mp (c.B_even.add even))

theorem play_one (body : List TagLetter) {n : ℕ} (even : Even n) :
    Plays (c.moves body) (c.blank c.r c.ratio n) := by
  have hit : c.action body [c.B+n] = c.blank c.r c.ratio n := by
    have tape : stream body [c.B+n] = [.b] := by
      simp [stream, c.even_head n even, output, nearyBody]
    exact c.as_blank (by simp [charge]) (by simp [tape, letters, value, bit])
      (by simp [tape]) (by simp [c.R_ratio, mul_comm]) c.r_pos.ne'
  rw [← hit]
  exact c.plays_action body _ (by simp [Nat.add_pos_left c.B_pos n])

private theorem split {g : ℚ} (even : ∃ k : ℤ, c.Q*g = 2*(k : ℚ)) (large : 2*c.P ≤ g) :
    ∃ i j : ℕ, g = 2*i + 2*j*c.R := by
  obtain ⟨k, hk⟩ := even
  have hq : (0 : ℚ) < c.Q := by exact_mod_cast Nat.zero_lt_of_lt c.Q_gt
  have lower : ((c.Q * c.P : ℕ) : ℤ) ≤ k := by
    have h := mul_le_mul_of_nonneg_left large hq.le
    have cast : (c.Q : ℚ) * c.P ≤ k := by linarith
    exact_mod_cast cast
  obtain ⟨a, _, ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime c.powers_coprime c.Q_gt
  let j := a * k.toNat % c.Q
  have mod1 : c.P * a ≡ 1 [MOD c.Q] := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt c.Q_gt] using ha
  have residue : c.P * j ≡ k.toNat [MOD c.Q] := by
    refine ((Nat.mod_modEq _ _).mul_left c.P).trans ?_
    rw [← mul_assoc]
    simpa only [one_mul] using mod1.mul_right k.toNat
  have jle : j < c.Q := Nat.mod_lt _ (Nat.zero_lt_of_lt c.Q_gt)
  have small : c.P * j ≤ k.toNat := by
    have h := Nat.mul_le_mul_left c.P jle.le
    rw [Nat.mul_comm c.P c.Q] at h
    omega
  obtain ⟨i, hi⟩ := (Nat.modEq_iff_exists_eq_add small).mp residue
  have balance : (k : ℚ) = c.P*(j : ℚ) + c.Q * (i : ℚ) := by
    have nonneg : 0 ≤ k := (Int.natCast_nonneg _).trans lower
    have conv : k = ((c.P * j + c.Q * i : ℕ) : ℤ) := by rw [← hi, Int.toNat_of_nonneg nonneg]
    exact_mod_cast conv
  refine ⟨i, j, ?_⟩
  rw [R_eq]
  field_simp
  linarith

theorem play_two (body : List TagLetter) {g : ℚ} (even : ∃ k : ℤ, c.Q*g = 2*(k : ℚ))
    (large : 2*c.P ≤ g) : Plays (c.moves body) (c.blank (c.r^2) (c.ratio^2) g) := by
  obtain ⟨i, j, rfl⟩ := c.split even large
  let w := [c.B + 2*i, c.B + 2*j]
  have tape : stream body w = [.b,.b] := by
    simp [w, stream, c.even_head _ (even_two_mul _), output, nearyBody]
  have hit : c.action body w = c.blank (c.r^2) (c.ratio^2) (2*i + 2*j*c.R) := by
    refine c.as_blank ?_ (by simp [tape, letters, value, bit]) (by simp [tape]) ?_
      (pow_ne_zero _ c.r_pos.ne')
    · simp [w, charge]
      ring
    · simp [w, c.R_ratio, mul_pow, mul_comm]
  rw [← hit]
  exact c.plays_action body _ (by simp [w, Nat.add_pos_left c.B_pos])

end Radix
end MatrixMortality.FiveState
