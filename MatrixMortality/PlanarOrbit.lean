import MatrixMortality.TwoSeedPumpPropagation
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# When can a planar orbit first hit a line?

For f(n+2) = (p/q) f(n+1) − f(n), with rational coefficient and
integer initial values a and b, the first zero is at most |a| + |b|.
The bound does not depend on the coefficient. The even and odd parts
of any nonsingular planar orbit have this form after rescaling.
-/

namespace MatrixMortality.PlanarOrbit
open scoped Matrix

/-- Integer coefficients testing the (n+1)st term without division. -/
def weights (p q : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | n+1 =>
    let (u,v) := weights p q n
    (p*u - q*v,q*u)

variable {p q : ℤ}

private theorem primitive (cop : IsCoprime p q) (n : ℕ) :
    IsCoprime (weights p q n).1 (weights p q n).2 ∧
    IsCoprime (weights p q n).1 q := by
  induction n with
  | zero => exact ⟨isCoprime_one_left,isCoprime_one_left⟩
  | succ n ih =>
    let u := (weights p q n).1
    let v := (weights p q n).2
    have den : IsCoprime (p*u - q*v) q := by
      rw [sub_eq_add_neg,← mul_neg]
      exact (cop.mul_left ih.2).add_mul_left_left (-v)
    have prev : IsCoprime (p*u - q*v) u := by
      rw [sub_eq_add_neg,add_comm]
      exact (ih.2.symm.mul_left ih.1.symm).neg_left.add_mul_right_left p
    exact ⟨den.mul_right prev,den⟩

private theorem energy (p q : ℤ) (n : ℕ) :
    let (u,v) := weights p q n
    q*u^2 - p*u*v + q*v^2 = q*(q^n)^2 := by
  induction n with
  | zero => simp [weights]
  | succ n ih =>
    simp only [weights,pow_succ q n]
    linear_combination q^2 * ih

private theorem grows (pos : 0 < q) (large : 2*q ≤ |p|) (n : ℕ) :
    (n : ℤ) + 1 ≤ |(weights p q n).1| ∧
      |(weights p q n).2| + 1 ≤ |(weights p q n).1| := by
  induction n with
  | zero => simp [weights]
  | succ n ih =>
    let u := (weights p q n).1
    let v := (weights p q n).2
    have gap : |v| + 1 ≤ |u| := ih.2
    have step : |q*u| + 1 ≤ |p*u - q*v| := by
      have h : |p| * |u| - q * |v| ≤ |p*u - q*v| := by
        simpa only [abs_mul,abs_of_pos pos] using abs_sub_abs_le_abs_sub (p*u) (q*v)
      rw [abs_mul,abs_of_pos pos]
      linarith only [pos,h,mul_le_mul_of_nonneg_left gap pos.le,
        mul_le_mul_of_nonneg_right large (abs_nonneg u)]
    have le : |u| ≤ |q*u| := by
      rw [abs_mul,abs_of_pos pos]
      exact le_mul_of_one_le_left (abs_nonneg _) pos
    refine ⟨?_,step⟩
    rw [Nat.cast_succ]
    exact (add_le_add_left (ih.1.trans le) 1).trans step

private theorem spreads (wide : 2 ≤ q) (small : |p| < 2*q) (n : ℕ) :
    (n : ℤ) + 1 ≤ |(weights p q n).1| + |(weights p q n).2| := by
  let u := (weights p q n).1
  let v := (weights p q n).2
  have pos : 0 < q := by omega
  have power : (n : ℤ) + 1 ≤ q^n := by
    have h : (n : ℤ) + 1 ≤ 2^n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
    exact h.trans (pow_le_pow_left₀ (by decide) wide n)
  have cross : -(p*u*v) ≤ 2*q*(|u| * |v|) := by
    have h : -(p*u*v) ≤ |p| * (|u| * |v|) := by
      simpa only [abs_mul,mul_assoc |p|] using neg_le_abs (p*u*v)
    exact h.trans (mul_le_mul_of_nonneg_right small.le (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
  have bound : q*(q^n)^2 ≤ q*(|u|+|v|)^2 := by
    have id : q*u^2 - p*u*v + q*v^2 = q*(q^n)^2 := energy p q n
    linear_combination cross - id - q * sq_abs u - q * sq_abs v
  exact power.trans ((sq_le_sq₀ (pow_nonneg pos.le n)
    (add_nonneg (abs_nonneg u) (abs_nonneg v))).mp (le_of_mul_le_mul_left bound pos))

/-- A reciprocal pair of characteristic roots, expressed without choosing roots. -/
def Recurs (x : ℚ) (f : ℕ → ℚ) := ∀ n, f (n+2) = x*f (n+1) - f n

variable {f : ℕ → ℚ}

theorem observe (p q : ℤ) (step : ∀ n, (q:ℚ)*f (n+2) = p*f (n+1) - q*f n) (n : ℕ) :
    (weights p q n).1 * f 1 - (weights p q n).2 * f 0 = (q:ℚ)^n * f (n+1) := by
  induction n generalizing f with
  | zero => simp [weights]
  | succ n ih =>
    have advance := ih (f := fun k => f (k+1)) (fun k => step (k+1))
    simp only [weights,Int.cast_sub,Int.cast_mul,pow_succ]
    linear_combination (q:ℚ) * advance - (weights p q n).1 * step 0

private theorem cyclic {x : ℚ} (recurs : Recurs x f) (few : x = -1 ∨ x = 0 ∨ x = 1)
    (n : ℕ) (hit : f n = 0) : ∃ k ≤ 2, f k = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases low : n ≤ 2
    · exact ⟨n,low,hit⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ n by omega)
    have jump : f (j+3) = (x^2-1)*f (j+1) - x*f j := by
      rw [recurs (j+1),recurs j]
      ring
    rcases few with rfl|rfl|rfl
    · exact ih j (by omega) (by linear_combination hit - jump)
    · exact ih (j+1) (by omega) (by linear_combination jump - hit)
    · exact ih j (by omega) (by linear_combination jump - hit)

private theorem height {a b : ℤ} (na : a ≠ 0) (nb : b ≠ 0) (cop : IsCoprime p q)
    (pos : 0 < q) (free : 2 ≤ q ∨ 2*q ≤ |p|) (n : ℕ)
    (eq : (weights p q n).1 * b = (weights p q n).2 * a) :
    n+1 ≤ a.natAbs + b.natAbs := by
  have h := (primitive cop n).1
  have left := Int.natAbs_le_of_dvd_ne_zero
    (h.dvd_of_dvd_mul_left (eq ▸ dvd_mul_right (weights p q n).1 b :
      (weights p q n).1 ∣ (weights p q n).2 * a)) na
  have right := Int.natAbs_le_of_dvd_ne_zero
    (h.symm.dvd_of_dvd_mul_left (eq.symm ▸ dvd_mul_right (weights p q n).2 a :
      (weights p q n).2 ∣ (weights p q n).1 * b)) nb
  by_cases high : 2*q ≤ |p|
  · have hi := (grows pos high n).1
    have hi' := (Int.abs_eq_natAbs _ ▸ hi :
      (n : ℤ) + 1 ≤ ((weights p q n).1.natAbs : ℤ))
    omega
  · have hi := spreads (free.resolve_right high) (lt_of_not_ge high) n
    have hi' : (n : ℤ) + 1 ≤
        ((weights p q n).1.natAbs : ℤ) + (weights p q n).2.natAbs := by
      simpa only [Int.abs_eq_natAbs] using hi
    omega

/-- A height bound independent of the rational trace. -/
theorem short {x : ℚ} {a b : ℤ} (step : Recurs x f) (first : f 0 = a) (next : f 1 = b)
    (hit : ∃ n, f n = 0) : ∃ k ≤ a.natAbs + b.natAbs, f k = 0 := by
  by_cases na : a = 0
  · exact ⟨0,Nat.zero_le _,by rw [first,na,Int.cast_zero]⟩
  by_cases nb : b = 0
  · exact ⟨1,by omega,by rw [next,nb,Int.cast_zero]⟩
  obtain ⟨n,h⟩ := hit
  let p := x.num
  let q : ℤ := x.den
  have pos : 0 < q := by unfold q; exact_mod_cast x.den_pos
  have eq : (p:ℚ) / q = x := by simpa [p,q] using x.num_div_den
  by_cases free : 2 ≤ q ∨ 2*q ≤ |p|
  case neg =>
    have mag := Int.abs_eq_natAbs p
    have few : x = -1 ∨ x = 0 ∨ x = 1 := by
      rw [← eq,show q = 1 by omega]
      rcases (show p = -1 ∨ p = 0 ∨ p = 1 by omega) with z|z|z <;> simp [z]
    obtain ⟨k,le,out⟩ := cyclic step few n h
    exact ⟨k,by omega,out⟩
  cases n with
  | zero => exact ⟨0,Nat.zero_le _,h⟩
  | succ n =>
    have nq : (q:ℚ) ≠ 0 := by exact_mod_cast pos.ne'
    have law (k : ℕ) : (q:ℚ)*f (k+2) = p*f (k+1) - q*f k := by
      rw [step k,← eq]
      field_simp
    have observeHit : (weights p q n).1 * (b:ℚ) = (weights p q n).2 * (a:ℚ) := by
      simpa only [h,mul_zero,first,next,sub_eq_zero] using observe p q law n
    exact ⟨n+1,height na nb x.isCoprime_num_den pos free n (by exact_mod_cast observeHit),h⟩

/-- Squaring removes the determinant up to rational scaling. -/
def stride (A : Square (Fin 2) ℚ) := A.det⁻¹ • A^2

theorem stride_unit {A : Square (Fin 2) ℚ} (ha : IsUnit A) :
    (stride A).det = 1 := by
  have nz : A.det ≠ 0 := (A.isUnit_iff_isUnit_det.mp ha).ne_zero
  rw [stride,Matrix.det_smul,Matrix.det_pow,Fintype.card_fin,inv_pow,
    inv_mul_cancel₀ (pow_ne_zero _ nz)]

theorem orbit {B : Square (Fin 2) ℚ} (hb : B.det = 1) (r c : Fin 2 → ℚ) (z : ℚ) :
    Recurs B.trace (fun n => z * (r ⬝ᵥ B^n *ᵥ c)) := by
  intro n
  dsimp only
  rw [pow_add,TwoSeedPumpPropagation.finTwo_cayleyHamilton,hb,one_smul,mul_sub,
    Matrix.mul_smul,mul_one,← pow_succ,Matrix.sub_mulVec,Matrix.smul_mulVec,
    dotProduct_sub,dotProduct_smul,smul_eq_mul]
  ring

end MatrixMortality.PlanarOrbit
