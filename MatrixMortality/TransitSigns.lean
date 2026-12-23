import MatrixMortality.SliceSigns
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Reciprocity along a chain of denominator parameters

In a four-crossing chain the quadratic obstruction at the middle
prime is the product of two endpoint signs. Two additional crossings
of a different kind change that product.
-/

namespace MatrixMortality.Transit

open scoped NumberTheorySymbols
open PowerSlice

variable {A C D P r s : ℕ} {x y : ℤ}

theorem symbol (eq : x ≡ y [ZMOD (r : ℤ)]) : J(x | r) = J(y | r) := by
  rw [jacobiSym.mod_left x, jacobiSym.mod_left y, show x % r = y % r from eq]

theorem signSquare (unit : IsCoprime x (r : ℤ)) : J(x | r) ^ 2 = 1 :=
  sq_eq_one_iff.mpr (jacobiSym.eq_one_or_neg_one (Int.isCoprime_iff_gcd_eq_one.mp unit))

theorem minus (x : ℤ) (r : ℕ) : J(-x | r) = J(-1 | r) * J(x | r) := by
  rw [← jacobiSym.mul_left, neg_one_mul]

theorem opposite (odd : Odd r) (opp : (s : ℤ) ≡ -(r : ℤ) [ZMOD 4]) :
    J(-1 | r) * J(-1 | s) = -1 := by
  have red := Nat.odd_iff.mp odd
  have mod : (s : ℤ) % 4 = -(r : ℤ) % 4 := opp
  have oddS : Odd s := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.at_neg_one odd, jacobiSym.at_neg_one oddS, ZMod.χ₄_nat_eq_if_mod_four,
    ZMod.χ₄_nat_eq_if_mod_four, if_neg (show r % 2 ≠ 0 by omega),
    if_neg (show s % 2 ≠ 0 by omega)]
  split_ifs with r1 s1 s1
  · omega
  · rfl
  · rfl
  · omega

theorem swapOpposite (odd : Odd r) (opp : (s : ℤ) ≡ -(r : ℤ) [ZMOD 4]) :
    J(r | s) = J(s | r) := by
  have red := Nat.odd_iff.mp odd
  have mod : (s : ℤ) % 4 = -(r : ℤ) % 4 := opp
  rw [← jacobiSym.quadratic_reciprocity_if red (show s % 2 = 1 by omega), if_neg (by omega)]

private theorem paired {u v : ℕ} (ro : Odd r) (so : Odd s) (uo : Odd u) (vo : Odd v)
    (rs : r % 4 = s % 4) (uv : u % 4 = v % 4) :
    J(r | u) * J(s | v) = J(u | r) * J(v | s) := by
  rw [← jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp ro) (Nat.odd_iff.mp uo),
    ← jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp so) (Nat.odd_iff.mp vo), rs, uv]
  split
  · exact neg_mul_neg _ _
  · rfl

private theorem exchange [hA : Fact A.Prime] [Fact P.Prime]
    (a2 : A ≠ 2) (p3 : P % 4 = 3) (pin : -(D : ℤ)*P ≡ r [ZMOD (A : ℤ)])
    (da : IsCoprime (D : ℤ) (A : ℤ)) :
    legendreSym P A = J(r | A) * J(D | A) := by
  have square := signSquare da
  rw [chiFlip p3 a2, jacobiSym.legendreSym.to_jacobiSym, ← symbol pin, neg_mul, ← mul_neg,
    jacobiSym.mul_left]
  linear_combination -J(-(P : ℤ) | A) * square

theorem middleSquare [Fact A.Prime] [Fact C.Prime] [Fact P.Prime]
    (ro : Odd r) (so : Odd s) (ao : Odd A) (co : Odd C) (do' : Odd D)
    (rs : r % 4 = s % 4) (ac : A % 4 = C % 4)
    (ds : (D : ℤ) ≡ -(s : ℤ) [ZMOD 4])
    (da : IsCoprime (D : ℤ) (A : ℤ)) (dc : IsCoprime (D : ℤ) (C : ℤ))
    (xr : IsCoprime x (r : ℤ))
    (ar : (A : ℤ) ≡ x [ZMOD (r : ℤ)]) (cs : (C : ℤ) ≡ -y [ZMOD (s : ℤ)])
    (cd : (C : ℤ) ≡ -(A : ℤ) [ZMOD (D : ℤ)]) (same : J(x | r) = J(y | s))
    (p3 : P % 4 = 3) (pa : -(D : ℤ)*P ≡ r [ZMOD (A : ℤ)])
    (pc : -(D : ℤ)*P ≡ s [ZMOD (C : ℤ)]) :
    legendreSym P (-(A : ℤ)*C) = 1 := by
  have a2 : A ≠ 2 := by
    have := Nat.odd_iff.mp ao
    omega
  have c2 : C ≠ 2 := by
    have := Nat.odd_iff.mp co
    omega
  have neg : ZMod.χ₄ P = -1 := by
    rw [ZMod.χ₄_nat_eq_if_mod_four, if_neg (by omega), if_neg (by omega)]
  rw [legendreSym.mul, legendreSym.at_neg (by omega), neg, neg_one_mul,
    exchange a2 p3 pa da, exchange c2 p3 pc dc]
  calc
    _ = -(J(r | A)*J(s | C)) * (J(D | A)*J(D | C)) := by ring
    _ = -(J(x | r) * (J(-1 | s)*J(x | r))) * (J(A | D)*(J(-1 | D)*J(A | D))) := by
      rw [paired ro so ao co rs ac, paired do' do' ao co rfl ac,
        symbol ar, symbol cs, symbol cd, minus y s, minus A D, ← same]
    _ = -(J(x | r)^2 * J(A | D)^2 * (J(-1 | s) * J(-1 | D))) := by ring
    _ = 1 := by norm_num [signSquare xr, signSquare da.symm, opposite so ds]

/-- Turn a square numerator times denominator into a square quotient. -/
theorem ratio [Fact P.Prime] (unit : IsCoprime (A : ℤ) (P : ℤ))
    (square : legendreSym P (-(A : ℤ)*C) = 1) :
    ∃ z : ℤ, legendreSym P z = 1 ∧ ∀ Q : ℤ, z ≡ Q [ZMOD (P : ℤ)] →
      (A : ℤ) * Q ≡ -(C : ℤ) [ZMOD (P : ℤ)] := by
  obtain ⟨u, v, h⟩ := unit
  let z := u * -(C : ℤ)
  have lift : (A : ℤ)*z ≡ -(C : ℤ) [ZMOD (P : ℤ)] := by
    refine Int.modEq_iff_add_fac.mpr ⟨-v*C, ?_⟩
    unfold z
    linear_combination C * h
  refine ⟨z, ?_, fun Q eq => (eq.symm.mul_left _).trans lift⟩
  have mul : (A : ℤ) * ((A : ℤ)*z) ≡ -(A : ℤ)*C [ZMOD (P : ℤ)] := by
    simpa only [mul_neg, neg_mul] using lift.mul_left (A : ℤ)
  have sq := sq_eq_one_iff.mpr (chiSign ⟨u, v, h⟩ : legendreSym P A = 1 ∨ legendreSym P A = -1)
  have hit := (chiMod mul).trans square
  calc
    legendreSym P z = legendreSym P A ^ 2 * legendreSym P z := by rw [sq, one_mul]
    _ = 1 := by
      rw [pow_two, mul_assoc, ← legendreSym.mul, ← legendreSym.mul]
      exact hit

end MatrixMortality.Transit
