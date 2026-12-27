import MatrixMortality.PacketProjection

/-!
# Paying for nearly neutral returns

The two readings use opposite transverse gains. At a primitive
point in a centre neighborhood use the absolute determinant with
the centre in forward travel, and a fixed ceiling divided by that
determinant backwards. An appropriate power of ordinary height
absorbs any reset of this weight during a uniform drop.
-/

namespace MatrixMortality.PacketBudget

section Centre

variable {K : Type*} [CommRing K]

/-- A rank-one perturbation of a scalar, fixing the ray of (s,t). -/
def turn (b s t h k : K) (z : K × K) : K × K :=
  (b*z.1+s*(h*z.1+k*z.2), b*z.2+t*(h*z.1+k*z.2))

/-- Determinant with the centre, in the order used for the height drop. -/
def transverse (s t : K) (z : K × K) : K := t*z.1-s*z.2

/-- Both the height change and the transverse change, for the
matrix and its adjugate. No assumption of primitivity is needed. -/
theorem exchange {a b s t h k : K} (fix : b+h*s+k*t = a) (z : K × K) :
    let u := turn b s t h k z
    let v := turn a s t (-h) (-k) z
    u.1+u.2-a*(z.1+z.2) = (h-k)*transverse s t z ∧
    v.1+v.2-b*(z.1+z.2) = -(h-k)*transverse s t z ∧
    transverse s t u = b*transverse s t z ∧
    transverse s t v = a*transverse s t z ∧
    turn a s t (-h) (-k) u = (a*b*z.1, a*b*z.2) := by
  unfold turn transverse
  dsimp
  refine ⟨?_, ?_, by ring, by ring, Prod.ext ?_ ?_⟩
  · linear_combination (z.1+z.2) * fix
  · linear_combination -(z.1+z.2) * fix
  · dsimp
    linear_combination -s*(h*z.1+k*z.2) * fix
  · dsimp
    linear_combination -t*(h*z.1+k*z.2) * fix

end Centre

section Cost

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem step {x y r s c R : K} {b : ℕ} (pos : 0 < y) (live : 1 ≤ r)
    (bound : s ≤ R) (nonneg : 0 ≤ s) (coef : 1 < c) (room : 2*R ≤ c^b)
    (drop : c*y ≤ x ∨ y ≤ x ∧ 2*s ≤ r) : 2*(y^b*s) ≤ x^b*r := by
  rw [← mul_assoc, mul_comm 2, mul_assoc]
  rcases drop with hard | soft
  · have hc : 0 < c := zero_lt_one.trans coef
    have heavy : 2*s ≤ c^b := (mul_le_mul_of_nonneg_left bound (by norm_num)).trans room
    calc
      _ ≤ y^b*c^b := mul_le_mul_of_nonneg_left heavy (by positivity)
      _ = (c*y)^b := by rw [mul_pow, mul_comm]
      _ ≤ x^b := pow_le_pow_left₀ (by positivity) hard _
      _ ≤ _ := le_mul_of_one_le_right (pow_nonneg ((mul_pos hc pos).le.trans hard) _) live
  · exact mul_le_mul (pow_le_pow_left₀ pos.le soft.1 _) soft.2
      (by positivity) (pow_nonneg (pos.le.trans soft.1) _)

/-- With R linear in the initial height one may take b logarithmic
in that height. The exponent n is then at most quadratic in bit length. -/
theorem duration (h w : ℕ → K) {n b : ℕ} {c R : K}
    (coef : 1 < c) (room : 2*R ≤ c^b)
    (height : ∀ i ≤ n, 1 ≤ h i) (weight : ∀ i ≤ n, 1 ≤ w i ∧ w i ≤ R)
    (drop : ∀ i < n, c*h (i+1) ≤ h i ∨ h (i+1) ≤ h i ∧ 2*w (i+1) ≤ w i) :
    2^n ≤ h 0 ^ b * R := by
  have cost (j : ℕ) (le : j ≤ n) : 2^j * (h j ^ b * w j) ≤ h 0 ^ b * R := by
    induction j with
    | zero =>
      rw [pow_zero, one_mul]
      exact mul_le_mul_of_nonneg_left (weight 0 le).2
        (pow_nonneg (zero_le_one.trans (height _ le)) _)
    | succ j ih =>
      rw [pow_succ, mul_assoc]
      have cut := step (zero_lt_one.trans_le (height _ le)) (weight j (by omega)).1
        (weight (j+1) le).2 (zero_le_one.trans (weight (j+1) le).1) coef room (drop j le)
      exact (mul_le_mul_of_nonneg_left cut (by positivity)).trans (ih (by omega))
  have last : 1 ≤ h n ^ b * w n :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (height n le_rfl)) (weight n le_rfl).1
  have paid : (2 : K)^n ≤ 2^n * (h n ^ b * w n) :=
    le_mul_of_one_le_right (by positivity) last
  exact paid.trans (cost n le_rfl)

end Cost

end MatrixMortality.PacketBudget
