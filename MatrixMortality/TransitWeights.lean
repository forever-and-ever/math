import MatrixMortality.TransitSigns

/-!
# Square factors in the four crossings

A fraction enters at all three internal vertices and at the
last mark. Its numerator and denominator are squares supported
on the level, hence invisible to reciprocity.
-/

namespace MatrixMortality.Transit

open PowerSlice
open scoped NumberTheorySymbols

/-- A positive square supported at primes of L. -/
structure Weight (L : ℕ) where
  /-- Square root before reducing at the different parameters. -/
  root : ℤ
  pos : 0 < root
  support : ∀ n : ℕ, IsCoprime (n : ℤ) (L : ℤ) → IsCoprime root (n : ℤ)

variable {L r s A C D P : ℕ} {x y : ℤ}

namespace Weight

/-- Coefficient in a denominator congruence. -/
def val (u : Weight L) : ℤ := u.root ^ 2

/-- Neutral weighting for an ordinary crossing. -/
def one (L : ℕ) : Weight L := ⟨1, by decide, fun _ _ => isCoprime_one_left⟩

theorem positive (u : Weight L) : 0 < u.val := pow_pos u.pos _

theorem unit (u : Weight L) (clean : IsCoprime (r : ℤ) (L : ℤ)) :
    IsCoprime u.val (r : ℤ) := (u.support r clean).pow_left

theorem sign (u : Weight L) (clean : IsCoprime (r : ℤ) (L : ℤ)) :
    J(u.val | r) = 1 := by
  rw [val, sq, jacobiSym.mul_left, ← sq, signSquare (u.support r clean)]

theorem erase (u v : Weight L) (clean : IsCoprime (r : ℤ) (L : ℤ))
    (eq : u.val*x ≡ v.val*y [ZMOD (r : ℤ)]) : J(x | r) = J(y | r) := by
  simpa only [jacobiSym.mul_left, u.sign clean, v.sign clean, one_mul] using symbol eq

theorem quotient (u v : Weight L) (clean : IsCoprime (r : ℤ) (L : ℤ))
    (cop : IsCoprime x (r : ℤ)) :
    ∃ z : ℤ, IsCoprime z (r : ℤ) ∧ u.val*z ≡ v.val*x [ZMOD (r : ℤ)] := by
  obtain ⟨i, j, eq⟩ := u.unit clean
  let y := v.val*x
  have hit : u.val*(i*y) ≡ y [ZMOD (r : ℤ)] := by
    refine Int.modEq_iff_add_fac.mpr ⟨j*y, ?_⟩
    linear_combination -y * eq
  exact ⟨_, (coprimeOfMod hit.symm ((v.unit clean).mul_left cop)).of_mul_left_right, hit⟩

theorem boost (u v : Weight L) [Fact P.Prime] (clean : IsCoprime (P : ℤ) (L : ℤ))
    (ready : legendreSym P (-(A : ℤ)*C) = 1) :
    legendreSym P (-(u.val*A)*(v.val*C)) = 1 := by
  have first : legendreSym P u.val = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, u.sign clean]
  have second : legendreSym P v.val = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, v.sign clean]
  rw [show -(u.val*A)*(v.val*C) = u.val*v.val*(-(A : ℤ)*C) by ring,
    legendreSym.mul, legendreSym.mul, first, second, ready, one_mul, one_mul]

/-- Choose the auxiliary prime and the two anchors. All three
level tags are independent; the sign test is imposed later. -/
theorem anchors (u v : Weight L) {α β γ : ℤ}
    (lp : 0 < L) (rp : 0 < r) (sp : 0 < s)
    (rl : IsCoprime (r : ℤ) (L : ℤ)) (sl : IsCoprime (s : ℤ) (L : ℤ))
    (xr : IsCoprime x (r : ℤ)) (ys : IsCoprime y (s : ℤ))
    (ua : IsCoprime α (L : ℤ)) (ub : IsCoprime β (L : ℤ)) (uc : IsCoprime γ (L : ℤ))
    (bound : ℕ) :
    ∃ D A C : ℕ, r+s+L < D ∧ D.Prime ∧ (D : ℤ) ≡ -β [ZMOD (L : ℤ)] ∧
      D+r+s+2*(L*r*D)+bound < A ∧ A.Prime ∧ (A : ℤ) ≡ α [ZMOD (L : ℤ)] ∧
      (A : ℤ) ≡ x [ZMOD (r : ℤ)] ∧ A < C ∧ C.Prime ∧
      (C : ℤ) ≡ γ [ZMOD (L : ℤ)] ∧ u.val*C ≡ v.val*(-y) [ZMOD (s : ℤ)] ∧
      v.val*C ≡ u.val*(-(A : ℤ)) [ZMOD (D : ℤ)] ∧
      u.val*r+v.val*D < A ∧ v.val*s+u.val*D < A := by
  obtain ⟨D, ld, pd, dl⟩ :=
    Nat.forall_exists_prime_gt_and_zmodEq (r+s+L) lp.ne' ub.neg_left
  let size := (u.val*r+v.val*D).toNat + (v.val*s+u.val*D).toNat
  obtain ⟨A, la, pa, al, ar⟩ := splitPrime lp rp rl.symm ua xr
    (D+r+s+2*(L*r*D)+bound+size)
  have big := show D+r+s+2*(L*r*D)+bound+
      ((u.val*r+v.val*D).toNat + (v.val*s+u.val*D).toNat) < A from la
  obtain ⟨w, ws, hitS⟩ := u.quotient v sl ys.neg_left
  obtain ⟨z, zl, zs⟩ := crt sl.symm γ w
  have free : IsCoprime z ((L*s : ℕ) : ℤ) := by
    rw [Nat.cast_mul]
    exact (coprimeOfMod zl.symm uc).mul_right (coprimeOfMod zs.symm ws)
  have apart : IsCoprime ((L*s : ℕ) : ℤ) (D : ℤ) := by
    rw [Nat.cast_mul]
    exact (primeAvoids (x := L) pd (by omega) (by omega)).mul_left
      (primeAvoids pd (by omega) (by omega))
  have ad : IsCoprime (A : ℤ) (D : ℤ) := (primeAvoids pa (by omega) (by omega)).symm
  obtain ⟨i, idu, hitD⟩ := v.quotient u (coprimeOfMod dl.symm ub.neg_left) ad.neg_left
  obtain ⟨C, lc, pc, cz, cd⟩ := splitPrime (Nat.mul_pos lp sp) pd.pos apart free idu A
  have pair : (C : ℤ) ≡ z [ZMOD (L : ℤ)*s] := by simpa using cz
  exact ⟨D, A, C, ld, pd, dl, by omega, pa, al, ar, lc, pc, (pair.of_mul_right _).trans zl,
    (((pair.of_mul_left _).trans zs).mul_left _).trans hitS,
    (cd.mul_left _).trans hitD, by omega, by omega⟩

private theorem weightedPin (u v : Weight L) (pa : A.Prime) (rp : 0 < r) (dp : 0 < D)
    (limit : u.val*r+v.val*D < A) :
    ∃ i : ℤ, v.val*(-(D : ℤ))*i ≡ u.val*r [ZMOD (A : ℤ)] ∧
      IsCoprime i (A : ℤ) ∧ IsCoprime (i-1) (A : ℤ) := by
  have left := mul_pos u.positive (Int.natCast_pos.mpr rp)
  have right := mul_pos v.positive (Int.natCast_pos.mpr dp)
  exact normalize (primeAvoids pa (by rw [mul_neg]; omega) (by rw [mul_neg]; omega))
    (primeAvoids pa (by omega) (by omega))
    (primeAvoids pa (by rw [mul_neg]; omega) (by rw [mul_neg]; omega))

theorem sieveClass (u v : Weight L) (pa : A.Prime) (pc : C.Prime) (rp : 0 < r) (sp : 0 < s)
    (dp : 0 < D) (lc : A < C)
    (high : u.val*r+v.val*D < A) (large : v.val*s+u.val*D < A) :
    ∃ z : ℤ, IsCoprime z ((A*C : ℕ) : ℤ) ∧ IsCoprime (z-1) ((A*C : ℕ) : ℤ) ∧
      ∀ P : ℕ, (P : ℤ) ≡ z [ZMOD ((A*C : ℕ) : ℤ)] →
        v.val*(-(D : ℤ)*P) ≡ u.val*r [ZMOD (A : ℤ)] ∧
        u.val*(-(D : ℤ)*P) ≡ v.val*s [ZMOD (C : ℤ)] := by
  have aPos := pa.pos
  have clean : IsCoprime (A : ℤ) (C : ℤ) := primeAvoids pc (by omega) (by omega)
  obtain ⟨i, ai, left, prev⟩ := weightedPin u v pa rp dp high
  obtain ⟨k, ck, right, next⟩ := weightedPin v u pc sp dp (D := D) (by omega)
  obtain ⟨z, zi, zk⟩ := crt clean i k
  simp only [Nat.cast_mul]
  refine ⟨z, (coprimeOfMod zi.symm left).mul_right (coprimeOfMod zk.symm right),
    (coprimeOfMod (zi.symm.sub (Int.ModEq.refl _)) prev).mul_right
      (coprimeOfMod (zk.symm.sub (Int.ModEq.refl _)) next), ?_⟩
  intro P hp
  rw [← mul_assoc, ← mul_assoc]
  exact ⟨(((hp.of_mul_right _).trans zi).mul_left _).trans ai,
    (((hp.of_mul_left _).trans zk).mul_left _).trans ck⟩

end Weight

end MatrixMortality.Transit
