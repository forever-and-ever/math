import MatrixMortality.DigitDebt

/-!
# A pair of readings determines the slope to high precision

After lowering the first height by p, the next height must rise
by one modulo p. Apart from one exceptional increment, a collision
of the two addresses then fixes one residue of the slope parameter.
-/

namespace MatrixMortality.DigitDebt

/-- Integral geometric sum, used after clearing negative heights. -/
def geo (x : ℤ) : ℕ → ℤ
  | 0 => 0
  | i+1 => 1+x*geo x i

private def second (i : ℤ) := i*(i-1)
private def third (i : ℤ) := i*(i-1)*(i-2)

variable {p x y : ℤ} {s t u v k : ℕ}

private theorem tangent (p y : ℤ) (i : ℕ) :
    ∃ z : ℤ, 6*geo (1+p*y) i = 6*i+3*p*y*second i+p^2*z := by
  induction i with
  | zero => exact ⟨0, by simp [geo, second]⟩
  | succ i ih =>
    obtain ⟨z,h⟩ := ih
    refine ⟨(1+p*y)*z+3*y^2*second i, ?_⟩
    unfold second at h ⊢
    rw [geo]
    push_cast
    linear_combination (1+p*y)*h

private theorem secant (p x y : ℤ) (i : ℕ) :
    ∃ z : ℤ, 6*(geo (1+p*x) i-geo (1+p*y) i) =
      p*(x-y)*(3*second i+p*(x+y)*third i+p^2*z) := by
  induction i with
  | zero => exact ⟨0, by simp [geo, second, third]⟩
  | succ i ih =>
    obtain ⟨z,h⟩ := ih
    obtain ⟨w,g⟩ := tangent p y i
    refine ⟨(1+p*x)*z+w+x*(x+y)*third i, ?_⟩
    unfold second at h g ⊢
    unfold third at h ⊢
    rw [geo, geo]
    push_cast
    linear_combination (1+p*x)*h + p*(x-y)*g

/-- The first two digit differences; later digits enter through H. -/
def clash (p : ℤ) (s t u v : ℕ) (H : ℤ → ℤ) (n : ℤ) : ℤ :=
  geo n s - geo n t + p*(geo n u-geo n v) + p^2*H n

variable {H : ℤ → ℤ}

private theorem slope (first : (t:ℤ) = s-p) (next : p ∣ (v:ℤ)-u-1)
    (tail : ∀ a b : ℤ, a-b ∣ H a-H b) (x y : ℤ) :
    ∃ z : ℤ, 6*(clash p s t u v H (1+p*x)-clash p s t u v H (1+p*y)) =
      p^2*(x-y)*(3*(2*((s:ℤ)-u)-1)+p*z) := by
  obtain ⟨a,ha⟩ := secant p x y s
  obtain ⟨b,hb⟩ := secant p x y t
  obtain ⟨c,hc⟩ := secant p x y u
  obtain ⟨d,hd⟩ := secant p x y v
  obtain ⟨f,hf⟩ := tail (1+p*x) (1+p*y)
  obtain ⟨j,hj⟩ := next
  have last : (v:ℤ) = u+1+p*j := by linarith only [hj]
  let delta : ℤ := 3*s^2 - 3*p*s+p^2-6*s+3*p+2
  let z := -3 + (x+y)*delta + a-b - 3*j*(2*u+1+p*j) +
    (x+y)*(third u-third v) + p*(c-d) + 6*f
  refine ⟨z, ?_⟩
  unfold clash z delta
  unfold second at ha hb hc hd
  unfold third at ha hb hc hd ⊢
  rw [first] at hb
  rw [last] at hd ⊢
  linear_combination ha - hb + p*hc - p*hd + 6*p^2*hf

/-- With a nonexceptional increment u−s, a common collision at two
slope parameters forces the parameters to agree to all but two digits. -/
theorem rigid (hp : Prime p) (three : ¬p ∣ 3)
    (first : (t:ℤ) = s-p) (next : p ∣ (v:ℤ)-u-1)
    (regular : ¬p ∣ 2*((s:ℤ)-u)-1)
    (tail : ∀ a b : ℤ, a-b ∣ H a-H b)
    (a : p^(2+k) ∣ clash p s t u v H (1+p*x))
    (b : p^(2+k) ∣ clash p s t u v H (1+p*y)) :
    p^k ∣ x-y := by
  obtain ⟨z,hz⟩ := slope first next tail x y
  have unit : ¬p ∣ 3*(2*((s:ℤ)-u)-1)+p*z := by
    intro bad
    have cut := dvd_sub bad (dvd_mul_right p z)
    rw [add_sub_cancel_right] at cut
    exact (hp.dvd_or_dvd cut).elim three regular
  have bound := dvd_mul_of_dvd_right (dvd_sub a b) (6:ℤ)
  rw [hz, pow_add, mul_assoc] at bound
  exact hp.pow_dvd_of_dvd_mul_right k unit
    ((mul_dvd_mul_iff_left (pow_ne_zero 2 hp.ne_zero)).mp bound)

end MatrixMortality.DigitDebt
