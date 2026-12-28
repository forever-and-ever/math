import Mathlib.Data.Nat.Factorization.Basic
import MatrixMortality.Peak

/-!
# Testing two ends of a long word

The middle may have arbitrary length. If the whole product stays
primitive at a level dividing both end determinants, that level
divides the lcm of the contents read inward from the two endpoints.
A false alarm at the bit-length cutoff costs a coprime split.
-/

namespace MatrixMortality.EndCover

open PrimitiveResidue Peak
open scoped Matrix

private theorem scale (r : ℤ) (v : Column) :
    content (r • v) = r.natAbs * content v := by
  simp [content, Int.gcd_mul_left]

private theorem reverse (A : Letter) (x : Column) :
    content (A *ᵥ x) * content (A.adjugate *ᵥ trim (A *ᵥ x)) =
      A.det.natAbs * content x := by
  have eq : (content (A *ᵥ x) : ℤ) • (A.adjugate *ᵥ trim (A *ᵥ x)) = A.det • x := by
    rw [← Matrix.mulVec_smul, trim_spec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  simpa only [scale, Int.natAbs_natCast] using congrArg content eq

/-- Read A from the source and the adjugate of B from the target.
No condition on the intermediate letter C other than the test on
the full product is needed. -/
theorem cover {A B : Letter} (C : Letter) {x : Column} (px : Primitive x) (nz : A.det ≠ 0)
    {m : ℕ} (a : m ∣ A.det.natAbs) (b : m ∣ B.det.natAbs)
    (clean : ∀ k : ℕ, k ∣ m → (∀ i j, (k : ℤ) ∣ (B*C*A) i j) → k = 1) :
    m ∣ Nat.lcm (content (A *ᵥ x))
      (content (B.adjugate *ᵥ trim (B *ᵥ (C *ᵥ trim (A *ᵥ x))))) := by
  let y := trim (A *ᵥ x)
  let v := C *ᵥ y
  let u := content (A.adjugate *ᵥ y)
  let w := content (B *ᵥ v)
  let l := Nat.lcm (content (A *ᵥ x)) (content (B.adjugate *ᵥ trim (B *ᵥ v)))
  have good : m.Coprime (u.gcd w) := by
    let k := m.gcd (u.gcd w)
    have left (i) : (k : ℤ) ∣ (A.adjugate *ᵥ y) i :=
      (Int.natCast_dvd_natCast.mpr ((Nat.gcd_dvd_right m (u.gcd w)).trans
        (Nat.gcd_dvd_left u w))).trans (content_dvd _ i)
    have right (i) : (k : ℤ) ∣ ((B*C) *ᵥ y) i := by
      rw [← Matrix.mulVec_mulVec]
      exact (Int.natCast_dvd_natCast.mpr ((Nat.gcd_dvd_right m (u.gcd w)).trans
        (Nat.gcd_dvd_right u w))).trans (content_dvd _ i)
    exact Nat.coprime_iff_gcd_eq_one.mpr (clean k (Nat.gcd_dvd_left ..)
      (seam (trim_primitive (image_ne px nz)) left right))
  have first : m ∣ u*l := by
    have eq : u * content (A *ᵥ x) = A.det.natAbs := by
      rw [mul_comm, reverse A x, show content x = 1 from px, mul_one]
    exact (a.trans eq.symm.dvd).trans (Nat.mul_dvd_mul_left u (Nat.dvd_lcm_left ..))
  have last : m ∣ w*l := by
    have div := b.trans (Nat.dvd_mul_right _ (content v))
    exact (div.trans (reverse B v).symm.dvd).trans
      (Nat.mul_dvd_mul_left w (Nat.dvd_lcm_right ..))
  exact good.dvd_of_dvd_mul_left ((Nat.gcd_mul_right u l w) ▸ Nat.dvd_gcd first last)

/-- Two powers with the same kernel modulo d separate at level d².
The input only has to be primitive at d. -/
theorem resolves {d u a b c e : ℤ} (nz : d ≠ 0) (unit : IsCoprime d u)
    {x y : Column} (live : ∃ i, IsCoprime d (x i))
    (first : ∀ i, d^2 ∣ a * y i + b * (d*u) * x i)
    (second : ∀ i, d^2 ∣ c * y i + e * (d*u) * x i) :
    d ∣ a*e - c*b := by
  obtain ⟨i, prime⟩ := live
  have both : d*d ∣ d*(u*(x i*(a*e - c*b))) := by
    rw [← pow_two, show d*(u*(x i*(a*e - c*b))) =
      a*(c*y i + e*(d*u)*x i) - c*(a*y i + b*(d*u)*x i) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right (second i) _) (dvd_mul_of_dvd_right (first i) _)
  exact prime.dvd_of_dvd_mul_left (unit.dvd_of_dvd_mul_left (Int.dvd_of_mul_dvd_mul_left nz both))

/-- At the bit-length cutoff the content of a raw reading is below
the split threshold to that power. -/
theorem ceiling {k n : ℕ} (pos : 0 < k) {A : Letter} (size : high A ≤ k^n)
    {x : Column} (small : height x < 2^n) : content (A *ᵥ x) < (2*k)^n := by
  have fits (y : Column) : content y ≤ height y := by
    rw [content, Int.gcd_eq_natAbs, height]
    by_cases h : (y 0).natAbs = 0
    · simp [h]
    exact (Nat.gcd_le_left _ (Nat.pos_of_ne_zero h)).trans (Nat.le_add_right ..)
  calc
    _ ≤ high A * height x := (fits _).trans (upper A x)
    _ ≤ k^n * height x := Nat.mul_le_mul_right _ size
    _ < k^n * 2^n := Nat.mul_lt_mul_of_pos_left small (Nat.pow_pos pos)
    _ = (2*k)^n := by rw [Nat.mul_pow, mul_comm]

private theorem collect {g z n : ℕ} {s : Finset ℕ} (sub : s ⊆ g.primeFactors)
    (each : ∀ p ∈ s, (p ^ g.factorization p) ^ n ∣ z) :
    (∏ p ∈ s, p ^ g.factorization p) ^ n ∣ z := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s fresh ih =>
    have pp := Nat.prime_of_mem_primeFactors (sub (Finset.mem_insert_self ..))
    have tail : s ⊆ g.primeFactors := (Finset.subset_insert p s).trans sub
    have other : (p ^ g.factorization p).Coprime (∏ q ∈ s, q ^ g.factorization q) :=
      Nat.coprime_prod_right_iff.mpr fun q hq =>
        Nat.coprime_pow_primes _ _ pp (Nat.prime_of_mem_primeFactors (tail hq))
          (fun eq => fresh (eq.symm ▸ hq))
    rw [Finset.prod_insert fresh, mul_pow]
    exact ((other.pow_left n).pow_right n).mul_dvd_of_dvd_of_dvd
      (each p (Finset.mem_insert_self ..))
      (ih tail fun q hq => each q (Finset.mem_insert_of_mem hq))

/-- Even two readings which do not join have to pay for a balanced
split if together they cover all the primes at the tested depth. -/
theorem split {g n r s k : ℕ} (nz : g ≠ 0) (left : 0 < r) (right : 0 < s)
    (small : r < k ^ n) (short : s < k ^ n) (joint : g ^ n ∣ r.lcm s) :
    ∃ a b : ℕ, a * b = g ∧ a.Coprime b ∧ a < k ∧ b < k := by
  let f (p : ℕ) := p ^ g.factorization p
  let take (p : ℕ) := (f p) ^ n ∣ r
  let _ : DecidablePred take := fun p => inferInstanceAs (Decidable ((f p) ^ n ∣ r))
  let a := ∏ p ∈ g.primeFactors with take p, f p
  let b := ∏ p ∈ g.primeFactors with ¬take p, f p
  have first : a ^ n ∣ r := collect (Finset.filter_subset _ _) fun p hp =>
    (Finset.mem_filter.mp hp).2
  have last : b ^ n ∣ s := by
    refine collect (Finset.filter_subset _ _) fun p hp => ?_
    obtain ⟨mem, miss⟩ := Finset.mem_filter.mp hp
    have pp := Nat.prime_of_mem_primeFactors mem
    have base : p ^ g.factorization p ∣ g :=
      (pp.pow_dvd_iff_le_factorization nz).mpr le_rfl
    have div := (pow_dvd_pow_of_dvd base n).trans joint
    have level := (pp.pow_dvd_iff_le_factorization (Nat.lcm_pos left right).ne').mp
      ((pow_mul p (g.factorization p) n).symm ▸ div)
    have alt : g.factorization p * n ≤ max (r.factorization p) (s.factorization p) := by
      simpa only [Nat.factorization_lcm left.ne' right.ne', Finsupp.sup_apply] using level
    rw [← pow_mul, pp.pow_dvd_iff_le_factorization right.ne']
    exact (le_max_iff.mp alt).resolve_left (fun too => miss (by
      change (p ^ g.factorization p) ^ n ∣ r
      rw [← pow_mul]
      exact (pp.pow_dvd_iff_le_factorization left.ne').mpr too))
  have cop : a.Coprime b := by
    refine Nat.coprime_prod_left_iff.mpr fun p hp =>
      Nat.coprime_prod_right_iff.mpr fun q hq => ?_
    obtain ⟨pm, yes⟩ := Finset.mem_filter.mp hp
    obtain ⟨qm, no⟩ := Finset.mem_filter.mp hq
    exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors pm)
      (Nat.prime_of_mem_primeFactors qm) (fun eq => no (eq ▸ yes))
  exact ⟨a, b, (Finset.prod_filter_mul_prod_filter_not _ take f).trans
      (Nat.prod_primeFactors_pow_factorization nz).symm, cop,
    lt_of_not_ge (fun le => small.not_ge
      ((Nat.pow_le_pow_left le n).trans (Nat.le_of_dvd left first))),
    lt_of_not_ge (fun le => short.not_ge
      ((Nat.pow_le_pow_left le n).trans (Nat.le_of_dvd right last)))⟩

end MatrixMortality.EndCover
