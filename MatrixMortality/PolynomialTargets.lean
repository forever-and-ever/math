import MatrixMortality.DenseMisses

/-!
# Polynomial targets: the character and the word

The character of a determinant recovers the two column signs. It survives
a square change of residue at the odd part of the measurement. In the other
direction a root of a shifted polynomial supplies the last translation.

Astra 6.3, elicited by @eternalism_4eva.
-/

namespace MatrixMortality.PolynomialTargets

open scoped NumberTheorySymbols
open DenseMisses

section Signs

variable {u v : ℕ}

private theorem odd (one : u % 4 = 1) : Odd u :=
  Nat.odd_iff.mpr (by omega)

private theorem ignoreMinus (a : ℤ) (one : u % 4 = 1) : J(-a | u) = J(a | u) := by
  rw [jacobiSym.neg a (odd one), ZMod.χ₄_nat_eq_if_mod_four,
    if_neg (by omega), if_pos one, one_mul]

/-- For F = (k,l) and W = (a,b), write H = L(F), L(W) = D g² and u = det(F,W).
The same formula works with either sign of H. -/
theorem determinantSign {a b k l D : ℕ} {c d H g : ℤ}
    (measure : c*a + d*b = D*g^2) (direction : c*k + d*l = H)
    (cross : (k : ℤ)*b - l*a = u) (b1 : b % 4 = 1) (l1 : l % 4 = 1)
    (u1 : u % 4 = 1) (bu : b.Coprime u) (du : D.Coprime u)
    (gu : IsCoprime g (u : ℤ)) :
    J(H*D | u) = J(k | l) * J(a | b) := by
  have row : H*b ≡ (D : ℤ)*g^2*l [ZMOD u] := by
    refine Int.modEq_iff_dvd.mpr ⟨-c, ?_⟩
    linear_combination b * direction - l * measure - c * cross
  have col : J(H | u) * J(b | u) = J(D | u) * J(l | u) := by
    simpa only [jacobiSym.mul_left, jacobiSym.sq_one' (Int.isCoprime_iff_gcd_eq_one.mp gu),
      mul_one] using Transit.symbol row
  have bs := Transit.signSquare bu.isCoprime
  have ds := Transit.signSquare du.isCoprime
  have left : (u : ℤ) ≡ (k : ℤ)*b [ZMOD l] :=
    Int.modEq_iff_dvd.mpr ⟨a, by linarith only [cross]⟩
  have right : (u : ℤ) ≡ -((l : ℤ)*a) [ZMOD b] :=
    Int.modEq_iff_dvd.mpr ⟨-(k : ℤ), by linarith only [cross]⟩
  have unit := Transit.signSquare (show IsCoprime (b : ℤ) l from by
    have aux : IsCoprime (b : ℤ) u := bu.isCoprime
    obtain ⟨s,t,h⟩ := aux
    exact ⟨s+t*k, -t*a, by linear_combination h + t * cross⟩)
  calc
    J(H*D | u) = J(l | u) * J(b | u) := by
      rw [jacobiSym.mul_left]
      linear_combination J(b | u) * J(D | u) * col - J(H | u) * J(D | u) * bs +
        J(l | u) * J(b | u) * ds
    _ = J(k | l) * J(a | b) := by
      rw [jacobiSym.quadratic_reciprocity_one_mod_four l1 (odd u1),
        jacobiSym.quadratic_reciprocity_one_mod_four b1 (odd u1),
        Transit.symbol left, Transit.symbol right, ignoreMinus _ b1,
        jacobiSym.mul_left, jacobiSym.mul_left,
        jacobiSym.quadratic_reciprocity_one_mod_four l1 (odd b1)]
      linear_combination J(k | l) * J(a | b) * unit

private theorem absSymbol (H : ℤ) (one : u % 4 = 1) : J(H | u) = J(H.natAbs | u) := by
  rw [Int.natCast_natAbs]
  rcases le_total 0 H with pos | neg
  · rw [abs_of_nonneg pos]
  · rw [abs_of_nonpos neg, ignoreMinus _ one]

/-- Keep the residue modulo 8 and 4D, but only the square class modulo the
odd part of H. Neither H nor D is required to be odd. -/
theorem squareTransfer {D e o : ℕ} {H x y : ℤ} (shape : H.natAbs = 2^e*o)
    (ho : Odd o) (u1 : u % 4 = 1) (v1 : v % 4 = 1)
    (low : u % 8 = v % 8) (same : u % (4*D) = v % (4*D))
    (twist : (u : ℤ)*y^2 ≡ (v : ℤ)*x^2 [ZMOD o])
    (xo : IsCoprime x (o : ℤ)) (yo : IsCoprime y (o : ℤ)) :
    J(H*D | u) = J(H*D | v) := by
  have high : J(o | u) = J(o | v) := by
    have pair : J(u | o) = J(v | o) := by
      simpa only [jacobiSym.mul_left, jacobiSym.sq_one' (Int.isCoprime_iff_gcd_eq_one.mp xo),
        jacobiSym.sq_one' (Int.isCoprime_iff_gcd_eq_one.mp yo), mul_one] using Transit.symbol twist
    rw [← jacobiSym.quadratic_reciprocity_one_mod_four u1 ho,
      ← jacobiSym.quadratic_reciprocity_one_mod_four v1 ho, pair]
  have two : J(2 | u) = J(2 | v) := by
    rw [jacobiSym.at_two (odd u1), jacobiSym.at_two (odd v1),
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₈_nat_eq_if_mod_eight,
      if_neg (show u % 2 ≠ 0 by omega), if_neg (show v % 2 ≠ 0 by omega), low]
  have fixed : J(D | u) = J(D | v) := by
    rw [jacobiSym.mod_right' D (odd u1), jacobiSym.mod_right' D (odd v1), same]
  rw [jacobiSym.mul_left, jacobiSym.mul_left, fixed, absSymbol H u1, absSymbol H v1, shape]
  push_cast
  rw [jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.pow_left, jacobiSym.pow_left, two, high]

end Signs

section Words

/-- The list is read from right to left. -/
def leg (i : ℕ) : List Bool := true :: List.replicate i false

/-- Oriented area with the first column on the left. -/
def det (x y : ℤ × ℤ) : ℤ := x.1*y.2 - x.2*y.1

variable {q h a b p r : ℤ} {source : ℤ × ℤ} {w : List Bool}

private theorem shift (i : ℕ) (q h : ℤ) (source : ℤ × ℤ) (w : List Bool) :
    let y := run q h source w
    run q h source (List.replicate i false ++ w) = (y.1 + 4*i*y.2,y.2) := by
  induction i with
  | zero => simp
  | succ i ih =>
    simp only [List.replicate_succ, List.cons_append, run, ih, Nat.cast_add, Nat.cast_one]
    exact Prod.ext (by dsimp; ring) rfl

private theorem turn {m v : ℤ} {i : ℕ} (start : run q h source w = (m*a,m*b))
    (time : a + 4*i*b = q^2*v) :
    run q h source (leg i ++ w) = (m*q^2*(h*v-b),m*q^2*v) := by
  simp only [leg, List.cons_append, run, shift, start]
  exact Prod.ext (by dsimp; linear_combination h*m * time)
    (by dsimp; linear_combination m * time)

private theorem ending (P : List Bool) {m v : ℤ}
    (start : run q h source w = (m*(h*v-r),m*v)) :
    let E := run q h (1,0) P
    let F := run q h (h,1) P
    run q h source (P ++ w) = (m*(v*F.1-r*E.1),m*(v*F.2-r*E.2)) := by
  induction P with
  | nil =>
    simp only [List.nil_append, run, start]
    exact Prod.ext (by dsimp; ring) (by dsimp; ring)
  | cons tag P ih =>
    cases tag with
    | false =>
      simp only [List.cons_append, run, ih]
      exact Prod.ext (by dsimp; ring) rfl
    | true =>
      simp only [List.cons_append, run, ih]
      exact Prod.ext (by dsimp; ring) rfl

private theorem delay {v : ℤ} (pos : 0 < r) (oddR : IsCoprime 4 r)
    (low : 4 ∣ q^2*v - (h*r-p)) (high : r ∣ q^2*v + p)
    (size : h*r - p ≤ q^2*v) :
    ∃ t : ℕ, h*r - p + 4*t*r = q^2*v := by
  have div : r ∣ q^2*v - (h*r-p) := by
    rw [show q^2*v - (h*r-p) = q^2*v + p - h*r by ring]
    exact dvd_sub high (dvd_mul_left _ _)
  obtain ⟨n,eq⟩ := oddR.mul_dvd low div
  have nn : 0 ≤ n := Int.nonneg_of_mul_nonneg_right
    (eq ▸ sub_nonneg.mpr size : 0 ≤ 4*r*n) (by omega)
  exact ⟨n.toNat, by rw [Int.toNat_of_nonneg nn]; linear_combination -eq⟩

/-- A root modulo the prescribed determinant buys the third turn. The raw
word lands with the exact scale q⁶ det(E,F); the requested column X itself
is primitive. No primality of the auxiliary determinant is needed here. -/
theorem landing (P : List Bool) (X : ℤ × ℤ) (c d : ℤ) {i j : ℕ}
    (first : a + 4*i*b = q^2*p) (second : h*p - b + 4*j*p = q^2*r)
    (pos : 0 < r) (oddR : IsCoprime 4 r) :
    let E := run q h (1,0) P
    let F := run q h (h,1) P
    let H := c*F.1 + d*F.2
    let v := det E X
    let δ := det E F
    det F X = r → IsCoprime r (p*H) →
    r ∣ q^2*δ*(c*X.1 + d*X.2) + p*H →
    4 ∣ q^2*v - (h*r-p) → h*r-p ≤ q^2*v →
    IsCoprime X.1 X.2 ∧ ∃ t : ℕ,
      run q h (a,b) (P ++ leg t ++ leg j ++ leg i) = (q^6*δ*X.1,q^6*δ*X.2) := by
  intro E F H v δ cross unit root low size
  obtain ⟨z,hz⟩ := root
  have reduced : r ∣ H*(q^2*v + p) := by
    refine ⟨z + q^2*(c*E.1 + d*E.2), ?_⟩
    have area : H*v = δ*(c*X.1+d*X.2) + (c*E.1+d*E.2)*r := by
      rw [← cross]
      dsimp only [H, v, δ, det]
      ring
    linear_combination hz + q^2 * area
  obtain ⟨t,time⟩ := delay pos oddR low (unit.of_mul_right_right.dvd_of_dvd_mul_left reduced) size
  have primitive : IsCoprime X.1 X.2 := by
    obtain ⟨s,u,hu⟩ := unit
    refine ⟨-(s+u*z)*F.2-u*q^2*δ*c, (s+u*z)*F.1-u*q^2*δ*d, ?_⟩
    have line : F.1*X.2 - F.2*X.1 = r := cross
    linear_combination hu - u * hz + (s+u*z) * line
  have start : run q h (a,b) [] = (1*a,1*b) := by simp [run]
  have play := ending P (turn (turn (turn start first) second) time)
  refine ⟨primitive,t,?_⟩
  rw [List.append_assoc, List.append_assoc, ← List.append_nil (leg i), play]
  rw [← cross]
  dsimp only [δ, v, E, F, det]
  exact Prod.ext (by dsimp; ring) (by dsimp; ring)

end Words

end MatrixMortality.PolynomialTargets
