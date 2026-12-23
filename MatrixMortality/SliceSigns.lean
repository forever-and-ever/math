import MatrixMortality.SquareBridge
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Two reciprocity switches

On the lower slice the sign corrects the target −A. On the upper
slice two primes A, K of the same class modulo four let us prescribe
the upper-left entry modulo N even when it is not 1.
-/

namespace MatrixMortality.PowerSlice

variable {A K R P : ℕ} {x y ε : ℤ}

theorem cancelMod (unit : IsCoprime x (R : ℤ)) {z : ℤ}
    (h : x*y ≡ x*z [ZMOD (R : ℤ)]) : y ≡ z [ZMOD (R : ℤ)] := by
  have diff : (R : ℤ) ∣ x * (z-y) := by
    rw [mul_sub]
    exact Int.modEq_iff_dvd.mp h
  exact Int.modEq_iff_dvd.mpr (unit.symm.dvd_of_dvd_mul_left diff)

theorem signUnit (sign : ε = 1 ∨ ε = -1) (n : ℤ) : IsCoprime ε n := by
  rcases sign with pos | neg
  · rw [pos]
    exact isCoprime_one_left
  · rw [neg]
    exact isCoprime_one_left.neg_left

theorem signTwice (sign : ε = 1 ∨ ε = -1) (t : ℤ) : ε * (ε * t) = t := by
  rw [← mul_assoc, ← sq, sq_eq_one_iff.mpr sign, one_mul]

private theorem chiMod [Fact P.Prime] (h : x ≡ y [ZMOD (P : ℤ)]) :
    legendreSym P x = legendreSym P y := by
  rw [legendreSym.mod P x, legendreSym.mod P y, show x % P = y % P from h]

theorem chiSign [hp : Fact P.Prime] (unit : IsCoprime x (P : ℤ)) :
    legendreSym P x = 1 ∨ legendreSym P x = -1 := by
  have nonzero : (x : ZMod P) ≠ 0 := by
    intro hx
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd x P).mp hx
    have contradiction := Int.isUnit_iff.mp (unit.symm.isUnit_of_dvd hd)
    have := hp.out.one_lt
    omega
  exact sq_eq_one_iff.mp (legendreSym.sq_one P nonzero)

private theorem chiNeg [Fact P.Prime] (p3 : P % 4 = 3) (t : ℤ) :
    legendreSym P (-t) = -legendreSym P t := by
  rw [legendreSym.at_neg (by omega), ZMod.χ₄_nat_eq_if_mod_four,
    if_neg (by omega), if_neg (by omega), neg_one_mul]

theorem lowerSquare [Fact A.Prime] [Fact P.Prime] (a3 : A % 4 = 3)
    (p3 : P % 4 = 3) (mod : (P : ℤ) ≡ ε * x [ZMOD (A : ℤ)])
    (pick : ε = legendreSym A x) (sign : ε = 1 ∨ ε = -1) :
    legendreSym P (-(A : ℤ)) = 1 := by
  rw [chiNeg p3, legendreSym.quadratic_reciprocity_three_mod_four a3 p3,
    neg_neg, chiMod mod]
  rcases sign with pos | neg
  · rw [pos, one_mul, ← pick, pos]
  · rw [neg, neg_one_mul, chiNeg a3, ← pick, neg, neg_neg]

private theorem chiFlip [Fact P.Prime] [hR : Fact R.Prime]
    (p3 : P % 4 = 3) (r2 : R ≠ 2) :
    legendreSym P R = legendreSym R (-(P : ℤ)) := by
  have odd := hR.out.eq_two_or_odd.resolve_left r2
  by_cases r1 : R % 4 = 1
  · rw [legendreSym.quadratic_reciprocity_one_mod_four r1 (by omega),
      legendreSym.at_neg r2, ZMod.χ₄_nat_eq_if_mod_four, if_neg (by omega),
      if_pos r1, one_mul]
  · have r3 : R % 4 = 3 := by omega
    rw [legendreSym.quadratic_reciprocity_three_mod_four r3 p3, chiNeg r3]

private theorem chiPair [ha : Fact A.Prime] [Fact K.Prime] [hr : Fact R.Prime]
    (a2 : A ≠ 2) (r2 : R ≠ 2) (same : K % 4 = A % 4) :
    legendreSym R A * legendreSym R K = legendreSym A R * legendreSym K R := by
  have odd := ha.out.eq_two_or_odd.resolve_left a2
  have oddR := hr.out.eq_two_or_odd.resolve_left r2
  by_cases a1 : A % 4 = 1
  · rw [legendreSym.quadratic_reciprocity_one_mod_four a1 r2,
      legendreSym.quadratic_reciprocity_one_mod_four (same.trans a1) r2]
  · have a3 : A % 4 = 3 := by omega
    have k3 := same.trans a3
    by_cases r1 : R % 4 = 1
    · rw [legendreSym.quadratic_reciprocity_one_mod_four r1 a2,
        legendreSym.quadratic_reciprocity_one_mod_four r1 (q := K) (by omega)]
    · have r3 : R % 4 = 3 := by omega
      rw [legendreSym.quadratic_reciprocity_three_mod_four a3 r3,
        legendreSym.quadratic_reciprocity_three_mod_four k3 r3, neg_mul_neg]

private theorem chiPairSign [ha : Fact A.Prime] [Fact K.Prime] (a2 : A ≠ 2)
    (same : K % 4 = A % 4) (sign : ε = 1 ∨ ε = -1) :
    legendreSym A ε = legendreSym K ε := by
  rcases sign with pos | neg
  · rw [pos, legendreSym.at_one, legendreSym.at_one]
  · have odd := ha.out.eq_two_or_odd.resolve_left a2
    rw [neg, legendreSym.at_neg_one a2, legendreSym.at_neg_one (p := K) (by omega),
      ZMod.χ₄_nat_eq_if_mod_four, ZMod.χ₄_nat_eq_if_mod_four, same,
      if_neg (show A % 2 ≠ 0 by omega), if_neg (show K % 2 ≠ 0 by omega)]

theorem upperSquare [Fact A.Prime] [Fact K.Prime] [Fact R.Prime] [Fact P.Prime]
    (a2 : A ≠ 2) (r2 : R ≠ 2) (same : K % 4 = A % 4)
    (pick : ε = legendreSym A x) (sign : ε = 1 ∨ ε = -1)
    (ra : (R : ℤ) ≡ ε * x [ZMOD (A : ℤ)]) (rk : (R : ℤ) ≡ ε [ZMOD (K : ℤ)])
    (unit : IsCoprime (K : ℤ) (R : ℤ))
    (p3 : P % 4 = 3) (mod : -(K : ℤ) * P ≡ A [ZMOD (R : ℤ)]) :
    legendreSym P (ε * R) = 1 := by
  have rule : legendreSym P ε = ε := by
    rcases sign with pos | neg
    · rw [pos, legendreSym.at_one]
    · rw [neg, chiNeg p3, legendreSym.at_one]
  have hit : legendreSym R (-(P : ℤ)) = legendreSym R A * legendreSym R K := by
    have square := sq_eq_one_iff.mpr (chiSign unit)
    rw [← chiMod mod, neg_mul, ← mul_neg, legendreSym.mul]
    linear_combination -legendreSym R (-(P : ℤ)) * square
  have square := sq_eq_one_iff.mpr (chiSign (signUnit sign (K : ℤ)))
  rw [legendreSym.mul, rule, chiFlip p3 r2, hit, chiPair a2 r2 same, chiMod ra, chiMod rk,
    legendreSym.mul, ← pick, chiPairSign a2 same sign]
  calc
    _ = ε ^ 2 * legendreSym K ε ^ 2 := by ring
    _ = 1 := by rw [square, sq_eq_one_iff.mpr sign, mul_one]

end MatrixMortality.PowerSlice
