import MatrixMortality.PrimeTransport
import MatrixMortality.PrimeBridge

/-!
# A reciprocal on signed residue vectors

The content at the denominator primes of the coefficient is
determined by the bottom coordinate alone. It is complementary
on the next step. Dividing the companion vector by that part,
rather than the entire content, makes the other losses act by
one scalar on both entries of the state.
-/

namespace MatrixMortality.DeepStates

open PrimeDepth

section Content

variable {N L a b : ℕ}

/-- Absolute entries after shifting by the pole are a,b. -/
theorem content (pair : a.Coprime b) (coef : N.Coprime L) :
    (N*b).gcd (L*a) = b.gcd L * a.gcd N := by
  let x := (N*b).gcd (L*a)
  have den : x.gcd L = b.gcd L := by
    unfold x
    rw [Nat.gcd_assoc, Nat.gcd_eq_right (dvd_mul_right L a), coef.gcd_mul_left_cancel]
  have num : x.gcd a = a.gcd N := by
    unfold x
    rw [Nat.gcd_assoc, Nat.gcd_eq_right (dvd_mul_left a L), pair.symm.gcd_mul_right_cancel,
      Nat.gcd_comm]
  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd ?_ ?_)
  · rw [← den, ← num]
    exact Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr (Nat.gcd_dvd_right _ _)
  · rw [mul_comm N]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  · exact Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)

/-- The next denominator label recovers the previous one in reverse. -/
theorem complement {t : ℕ} (pair : a.Coprime b) (np : 0 < N)
    (bottom : b.gcd L * a.gcd N * t = L*a) :
    b.gcd L * t.gcd L = L := by
  obtain ⟨u, hu⟩ := Nat.gcd_dvd_left a N
  have top : u.Coprime (b.gcd L) := by
    have left : u ∣ a := ⟨a.gcd N, hu.trans (mul_comm ..)⟩
    exact (pair.of_dvd_left left).of_dvd_right (Nat.gcd_dvd_left _ _)
  have reduced : b.gcd L * t = L*u := by
    refine Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_right a np) ?_
    calc
      _ = b.gcd L * a.gcd N * t := by ring
      _ = L*a := bottom
      _ = a.gcd N * (L*u) := by rw [← mul_assoc, mul_comm (a.gcd N) L, mul_assoc, ← hu]
  rw [← Nat.gcd_mul_left, reduced, mul_comm (b.gcd L) L, Nat.gcd_mul_left,
    top.gcd_eq_one, mul_one]

end Content

section Signed

variable {K : Type*} [Field K] {N L ε g c : K}

/-- Integral lift, before dividing common factors. -/
def flip (ε N L : K) (v : K × K) : K × K := (ε*N*v.2,L*v.1)

/-- Keep the N-part of the content in the companion. -/
def state (ε N L g : K) (v : K × K) := (v,scale (1/g) (flip ε N L v))

/-- The c removed at N divides both recorded columns at once. -/
theorem forward (k : K) (v : K × K) (sign : ε^2 = 1)
    (nu : N ≠ 0) (lu : L ≠ 0) (gu : g ≠ 0) (cu : c ≠ 0) :
    let w := (state ε N L g v).2
    let u := upper k v
    let z := scale (1/(g*c)) (flip ε N L u)
    state ε N L (L/g) z =
      (scale (1/c) (lower (ε*L*k/N) w), scale (ε*N/c) u) := by
  unfold state scale flip lower upper
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · dsimp
    field_simp
  · dsimp
    field_simp
    ring_nf
    rw [sign]
    ring
  · dsimp
    field_simp
  · dsimp
    field_simp

/-- The inverse lift takes the signed column back with positive
scale NL, for either orientation of the projectivity. -/
theorem backward (k N L : K) (v : K × K) (sign : ε^2 = 1) :
    upper (-k) (scale ε (flip ε N L (flip ε N L (upper k v)))) = scale (N*L) v := by
  unfold upper flip scale
  refine Prod.ext ?_ ?_
  · dsimp
    linear_combination N*L*v.1 * sign
  · dsimp
    linear_combination L*N*v.2 * sign

end Signed

/-- An extra translation above the wide precision controls the
quotient even when the next step divides by a large prime power.
Use the same lemma after reflection for the inverse lift. -/
theorem steer {F M x y u : ℤ} (unit : IsCoprime u M) (same : x ≡ y [ZMOD F]) :
    ∃ i : ℤ, x + F*u*i ≡ y [ZMOD F*M] := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_add_fac.mp same
  obtain ⟨a, b, eq⟩ := unit
  refine ⟨a*k, Int.modEq_iff_add_fac.mpr ⟨b*k, ?_⟩⟩
  linear_combination hk - F*k*eq

end MatrixMortality.DeepStates
