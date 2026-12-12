import Mathlib.Tactic

/-!
# Alternating bits of an ordinal

A letter need only store the even-numbered bits of its position in a
packet. The odd-numbered bits will arrive for free from the clock.
Quaternary digits 0 and 1 encode the stored bits; a digit 2 names a type.
-/

namespace MatrixMortality.Echo

/-- Retain the low bit of each of d quaternary digits. -/
def stripe : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, x => x%2+4*stripe d (x/4)

namespace Stripe

variable {d a b x y : ℕ}

private theorem split (d x : ℕ) : stripe (d+1) x = x%2+4*stripe d (x/4) := rfl

theorem le (d x : ℕ) : stripe d x ≤ x := by
  induction d generalizing x with
  | zero => simp [stripe]
  | succ d ih =>
    rw [stripe]
    have := ih (x/4)
    omega

theorem size (d x : ℕ) : 3*stripe d x+1 ≤ 4^d := by
  induction d generalizing x with
  | zero => simp [stripe]
  | succ d ih =>
    rw [stripe,pow_succ]
    have := ih (x/4)
    omega

theorem top (h : x < 4^d) :
    stripe (d+1) x = stripe d x ∧ stripe (d+1) (4^d+x) = 4^d+stripe d x := by
  induction d generalizing x with
  | zero =>
    have : x=0 := by simpa using h
    subst x
    decide
  | succ d ih =>
    have bound : x/4 < 4^d := by rw [pow_succ] at h; omega
    obtain ⟨low,high⟩ := ih bound
    rw [pow_succ 4 d, split (d+1) x, split (d+1), split d x, low,
      show (4^d*4+x)/4=4^d+x/4 by omega, high]
    omega

theorem double (d x : ℕ) (h : x < 4^d) (i : ℕ) (bit : i<2) :
    stripe (d+1) (2*x+i)+2*stripe d x=2*x+i := by
  induction d generalizing x i with
  | zero =>
    have : x=0 := by simpa using h
    simp [this,stripe,Nat.mod_eq_of_lt bit]
  | succ d ih =>
    have bound : x/4 < 4^d := by rw [pow_succ] at h; omega
    have carry := ih (x/4) bound (x/2%2) (by omega)
    rw [split (d+1), split d x, show (2*x+i)/4=2*(x/4)+x/2%2 by omega]
    omega

/-- No difference of two stripes has a lowest nonzero digit equal to two. -/
private theorem gap (d x y a k : ℕ)
    (eq : stripe d x + 2*4^a = stripe d y + k*4^(a+1)) : False := by
  induction a generalizing d x y with
  | zero =>
    cases d <;> simp [stripe] at eq <;> omega
  | succ a ih =>
    cases d with
    | zero =>
      have z : 2*4^(a+1)=k*4^(a+1+1) := by simpa [stripe] using eq
      have prod : 4^(a+1)*2=4^(a+1)*(k*4) := by rw [mul_comm _ 2,z,pow_succ 4 (a+1)]; ring
      have : 2=k*4 := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 4^(a+1)) prod
      omega
    | succ d =>
      rw [stripe,stripe,pow_succ 4 (a+1),pow_succ 4 a] at eq
      refine ih d (x/4) (y/4) ?_
      rw [pow_succ 4 a]
      simp only [← Nat.mul_assoc] at eq ⊢
      omega

private theorem ordered (lt : a<b)
    (eq : stripe d x + 2*4^a = stripe d y + 2*4^b) : False := by
  obtain ⟨k,hk⟩ := pow_dvd_pow (4 : ℕ) lt
  change 4^b=4^(a+1)*k at hk
  exact gap d x y a (2*k) (by rw [eq,hk]; ring)

/-- A stripe plus one tag bit in an odd position identifies both summands. -/
theorem separate (eq : stripe d x + 2*4^a = stripe d y + 2*4^b) :
    a=b ∧ stripe d x=stripe d y := by
  rcases lt_trichotomy a b with lt | rfl | gt
  · exact False.elim (ordered lt eq)
  · exact ⟨rfl,Nat.add_right_cancel eq⟩
  · exact False.elim (ordered gt eq.symm)

end Stripe
end MatrixMortality.Echo
