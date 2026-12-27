import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A finite supply of matrices for unbounded shear runs

A change of frame on either side turns one integral run into a
strictly positive matrix. Inside the new coordinates two expanding
matrices read a digit by acting on opposite sides of the run.
The least-significant digit can use a nonstandard spacing.
-/

namespace MatrixMortality.PositivePart

/-- Nonnegative determinant-one integral matrices of level m.
The determinant equation forces the diagonals to be one modulo
m once the top left is one and the lower left is zero there. -/
def Level (m a b c d : ℕ) : Prop :=
  a*d = b*c+1 ∧ a ≡ 1 [MOD m] ∧ m ∣ c

/-- A product at level m with bottom row exceeding its top row
by (m-1,1) is indecomposable. The family L U^(jm) L^(m-1)
has this property. -/
theorem atom {m a b c d x y z w : ℕ} (large : 2 ≤ m)
    (left : Level m a b c d) (right : Level m x y z w)
    (first : c*x+d*z+1 = a*x+b*z+m) (last : c*y+d*w = a*y+b*w+1) :
    (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨ (x = 1 ∧ y = 0 ∧ z = 0 ∧ w = 1) := by
  obtain ⟨det, _, bot⟩ := left
  obtain ⟨det', _, bot'⟩ := right
  have ap : 0 < a := Nat.pos_of_mul_pos_right (by omega : 0 < a*d)
  have wp : 0 < w := Nat.pos_of_mul_pos_left (by omega : 0 < x*w)
  by_cases le : c ≤ a
  · left
    have more : b < d := by
      by_contra! h
      have := Nat.add_le_add (Nat.mul_le_mul_right y le) (Nat.mul_le_mul_right w h)
      omega
    have bound : a*b+a ≤ b*c+1 := by
      rw [← det, ← Nat.mul_succ]
      exact Nat.mul_le_mul_left a more
    have one : a = 1 := by
      have := Nat.mul_le_mul_left b le
      rw [Nat.mul_comm b a] at this
      omega
    have zero : c = 0 := by
      by_contra! nz
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) bot
      omega
    have one' : d = 1 := by simpa [one, zero] using det
    omega
  · right
    have more : b < d := by
      by_contra! h
      have limit : a*d ≤ b*c := (Nat.mul_le_mul (Nat.le_of_not_ge le) h).trans_eq (Nat.mul_comm _ _)
      omega
    have room := Nat.add_le_add (Nat.mul_le_mul_right y (Nat.lt_of_not_ge le))
      (Nat.mul_le_mul_right w more)
    have unit : y = 0 ∧ w = 1 := by
      simp only [Nat.succ_mul] at room
      omega
    have cap := Nat.add_le_add (Nat.mul_le_mul_right x (Nat.lt_of_not_ge le))
      (Nat.mul_le_mul_right z more)
    have zero : z = 0 := by
      by_contra! nz
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) bot'
      simp only [Nat.succ_mul] at cap
      omega
    have one : x = 1 := by simpa [unit.2, zero] using det'
    exact ⟨one, unit.1, zero, unit.2⟩

/-- Explicit indecomposables with distinct top-right entries. -/
theorem family {m : ℕ} (large : 2 ≤ m) (j : ℕ) :
    let b := j*m
    let a := 1+b*(m-1)
    let d := b+1
    Level m a b (a+(m-1)) d := by
  let b := j*m
  let a := 1+b*(m-1)
  have step : m ∣ b := dvd_mul_left _ _
  have tag : a ≡ 1 [MOD m] := by
    have zero := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left step (m-1))
    simpa only [Nat.add_zero] using (Nat.ModEq.refl 1).add zero
  refine ⟨by ring, tag, ?_⟩
  have full : 1+(m-1) = m := by omega
  exact Nat.modEq_zero_iff_dvd.mp ((tag.add_right (m-1)).trans
    (by rw [full]; exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))

private theorem digit {b d m R k : ℕ} (bp : 1 < b) (rp : 0 < R)
    (unit : d.Coprime b) (level : m ∣ d) (tag : b ≡ 1 [MOD m])
    (large : b*R+d*b ≤ k) :
    ∃ i < b, ∃ z, R ≤ z ∧ z < k ∧ z ≡ k [MOD m] ∧ b*z+d*i = k := by
  obtain ⟨t, zero, hit⟩ := Nat.chineseRemainder unit 0 k
  obtain ⟨j, eq⟩ := Nat.modEq_zero_iff_dvd.mp zero
  have jhit : d*j ≡ k [MOD b] := eq ▸ hit
  let i := j % b
  have ip : i < b := Nat.mod_lt j (by omega)
  have pass : d*i ≡ k [MOD b] := ((Nat.mod_modEq j b).mul_left d).trans jhit
  have cap := Nat.mul_le_mul_left d ip.le
  obtain ⟨z, remainder⟩ := (Nat.modEq_iff_dvd' (by omega : d*i ≤ k)).mp pass
  have keep : R ≤ z := Nat.le_of_mul_le_mul_left (by omega : b*R ≤ b*z) (by omega)
  have down : z < b*z := by
    simpa using Nat.mul_lt_mul_of_pos_right bp (rp.trans_le keep)
  have whole : b*z+d*i = k := by omega
  have same : z ≡ k [MOD m] := by
    have empty : d*i ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left level _)
    have merge := ((tag.mul_right z).add empty).symm
    simpa only [one_mul, add_zero, whole] using merge
  exact ⟨i, ip, z, keep, by omega, same, whole⟩

open Matrix

/-- The matrix alphabet and the changes of frame live over ℚ. -/
abbrev Plane := Matrix (Fin 2) (Fin 2) ℚ

/-- An upper run of size k/R. -/
def run (R k : ℕ) : Plane := !![1, (k:ℚ)/R; 0, 1]

/-- Leading digit matrix, with digit d i/R. -/
def lead (p R d i : ℕ) : Plane := !![(p:ℚ), ((d:ℚ)*i/R)/p; 0, 1/(p:ℚ)]

/-- The right factor expands the second coordinate. -/
def trail (p : ℕ) : Plane := !![1/(p:ℚ), 0; 0, (p:ℚ)]

private theorem readDigit {p R : ℕ} (d i z : ℕ) (hp : 0 < p) (hr : 0 < R) :
    lead p R d i * run R z * trail p = run R (p^2*z+d*i) := by
  have np : (p:ℚ) ≠ 0 := by positivity
  have nr : (R:ℚ) ≠ 0 := by positivity
  simp [lead, run, trail, np]
  field_simp

/-- A finite family of framed matrices covers every run on a
prescribed progression. The denominators of the frames may force
d to be a large multiple of the congruence level. -/
theorem spell (M : Submonoid Plane) {G J H K : Plane} (left : J*G = 1) (right : K*H = 1)
    {p R d m a : ℕ} (big : 1 < p^2) (rp : 0 < R) (unit : d.Coprime (p^2))
    (level : m ∣ d) (tag : p^2 ≡ 1 [MOD m])
    (front : ∀ i < p^2, G*lead p R d i*J ∈ M) (back : H*trail p*K ∈ M)
    (base : ∀ k, R ≤ k → k < p^2*R+d*p^2 → k ≡ a [MOD m] → G*run R k*K ∈ M)
    (k : ℕ) (high : R ≤ k) (code : k ≡ a [MOD m]) : G*run R k*K ∈ M := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases lt_or_ge k (p^2*R+d*p^2) with small | large
    · exact base k high small code
    obtain ⟨i, ip, z, keep, down, same, whole⟩ := digit big rp unit level tag large
    have inside := ih z down keep (same.trans code)
    have outer := M.mul_mem (M.mul_mem (front i ip) inside) back
    have hp : 0 < p := Nat.pos_of_ne_zero fun e => by simp [e] at big
    have peel : (G*lead p R d i*J)*(G*run R z*K)*(H*trail p*K) = G*run R k*K := by
      calc
        _ = G*lead p R d i*(J*G)*run R z*(K*H)*trail p*K := by simp only [mul_assoc]
        _ = G*(lead p R d i*run R z*trail p)*K := by
          simp only [left, right, mul_one, mul_assoc]
        _ = _ := by rw [readDigit d i z hp rp, whole]
    exact peel ▸ outer

/-- A list of run matrices equipped with changes of frame at the
cuts. The true letters belong to M only after the changes. -/
inductive Framed (M : Submonoid Plane) : Plane → Plane → List Plane → Prop where
  | nil (G : Plane) : Framed M G G []
  | cons {G H J K x : Plane} {xs : List Plane} (cancel : K*H = 1)
      (realized : G*x*K ∈ M) (rest : Framed M H J xs) :
      Framed M G J (x :: xs)

private theorem assemble {M : Submonoid Plane} {G H : Plane} {xs : List Plane}
    (p : Framed M G H xs) (endFrame : H ∈ M) : G*xs.prod ∈ M := by
  induction p with
  | nil => simpa using endFrame
  | @cons G H J K x xs cancel realized _ ih =>
    have eq : G*(x :: xs).prod = G*x*K*(H*xs.prod) := by
      calc
        _ = G*x*(K*H)*xs.prod := by rw [cancel, mul_one, List.prod_cons, mul_assoc]
        _ = _ := by simp only [mul_assoc]
    exact eq.symm ▸ M.mul_mem realized (ih endFrame)

/-- At identity endpoints the changes of frame leave no extra
letters to spell. -/
theorem telescope {M : Submonoid Plane} {xs : List Plane} (p : Framed M 1 1 xs) :
    xs.prod ∈ M := by simpa using assemble p M.one_mem

/-- The leading matrix is an affine function of a rank-one
projector. This separates sign control from the two denominators
introduced by the change of frame. -/
theorem projector (G J : Plane) (cancel : G*J = 1) {p : ℚ} (np : p ≠ 0) (c : ℚ) :
    p • (G * !![p, c/p; 0, 1/p] * J) =
      1 + G * !![p^2-1, c; 0, 0] * J := by
  have core : p • (!![p, c/p; 0, 1/p] : Plane) = 1 + !![p^2-1, c; 0, 0] := by
    simp [Matrix.one_fin_two, np, sq, mul_div_cancel₀]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, core, mul_add, mul_one, add_mul, cancel]

/-- A family with two common eigenlines. For integer x congruent to
one modulo 2m, the only possible denominator primes divide x. -/
def pulse (m x : ℚ) : Plane :=
  !![(x+1/x)/2, (x-1/x)/(2*m); m*(x-1/x)/2, (x+1/x)/2]

/-- Products multiply the two parameters. -/
theorem sync {m x y : ℚ} (hm : m ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    pulse m x * pulse m y = pulse m (x*y) := by
  simp only [pulse, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

/-- One lower shift tests equality of products. Undo a lower shift
of size m at either end to expose both quotients on the diagonal. -/
theorem compare {m x y : ℚ} (hm : m ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    let peel : Plane := !![1, 0; -m, 1]
    peel * pulse m x * !![1, 0; 2*m, 1] * pulse m y * peel =
      !![x/y, (x*y-(x/y+y/x)/2)/m; 0, y/x] := by
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pulse] <;> field_simp <;> ring

end MatrixMortality.PositivePart
