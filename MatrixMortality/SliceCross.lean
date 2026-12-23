import MatrixMortality.PowerSlice

/-!
# A power with both shear steps divisible by the level

Unlike the usual slice reduction, each move can be rotated through
a quarter turn without leaving the two available shear subgroups.
-/

namespace MatrixMortality.PowerSlice

/-- Both coordinates are moved in steps divisible by N. -/
inductive Cross (N : ℕ) (a C : ℤ) : ℤ → ℤ → Prop where
  | start : Cross N a C a C
  | top {x y z : ℤ} (past : Cross N a C x y) (move : x ≡ z [ZMOD (N : ℤ)*y]) :
      Cross N a C z y
  | bottom {x y z : ℤ} (past : Cross N a C x y) (move : y ≡ z [ZMOD (N : ℤ)*x]) :
      Cross N a C x z

variable {N b A c R P : ℕ} {a C ε : ℤ}

private theorem ratioSquare [Fact A.Prime] [Fact R.Prime] [Fact c.Prime] [Fact P.Prime]
    (a4 : A % 4 = 1) (c2 : c ≠ 2) (r2 : R ≠ 2) (p3 : P % 4 = 3)
    (pick : ε = legendreSym A c) (sign : ε = 1 ∨ ε = -1)
    (ra : (R : ℤ) ≡ ε*c [ZMOD (A : ℤ)]) (pr : (P : ℤ) ≡ -(A : ℤ) [ZMOD (R : ℤ)])
    (pc : (P : ℤ) ≡ -1 [ZMOD (c : ℤ)]) :
    ∃ z : ℤ, legendreSym P z = 1 ∧
      ∀ Q : ℤ, z ≡ Q [ZMOD (P : ℤ)] → ε*R ≡ (c : ℤ)*Q [ZMOD (P : ℤ)] := by
  have cs : legendreSym P c = 1 := by
    rw [chiFlip p3 c2, chiMod pc.neg, neg_neg, legendreSym.at_one]
  have es : legendreSym P ε = ε := by
    rcases sign with pos | neg
    · rw [pos, legendreSym.at_one]
    · rw [neg, legendreSym.at_neg_one (by omega), ZMod.χ₄_nat_eq_if_mod_four,
        if_neg (by omega), if_neg (by omega)]
  have ae : legendreSym A ε = 1 := by
    rcases sign with pos | neg
    · rw [pos, legendreSym.at_one]
    · rw [neg, legendreSym.at_neg_one (by omega), ZMod.χ₄_nat_eq_if_mod_four,
        if_neg (by omega), if_pos a4]
  have win : legendreSym P (ε*R) = 1 := by
    rw [legendreSym.mul, es, chiFlip p3 r2, chiMod pr.neg, neg_neg,
      legendreSym.quadratic_reciprocity_one_mod_four a4 r2, chiMod ra, legendreSym.mul,
      ae, one_mul, ← pick, ← sq, sq_eq_one_iff.mpr sign]
  obtain ⟨i, j, ij⟩ := (coprimeOfMod pc.symm isCoprime_one_left.neg_left).symm
  have matchZ : ε*R ≡ (c : ℤ)*(i*(ε*R)) [ZMOD (P : ℤ)] := by
    refine Int.modEq_iff_add_fac.mpr ⟨-(j*(ε*R)), ?_⟩
    linear_combination (ε*R) * ij
  refine ⟨i*(ε*R), ?_, fun _ h => matchZ.trans (h.mul_left _)⟩
  simpa only [legendreSym.mul, cs, one_mul, win] using (chiMod matchZ).symm.trans win

private theorem opening (level : 1 < N) (base : 1 < b)
    (one : a ≡ 1 [ZMOD (N : ℤ)]) (cop : IsCoprime a C) (unit : IsCoprime C (N : ℤ)) :
    ∃ c A : ℕ, 4*N+b < c ∧ c.Prime ∧ c < A ∧ A.Prime ∧ A % 4 = 1 ∧
      (A : ℤ) ≡ 1 [ZMOD (N : ℤ)] ∧ Cross N a C A c := by
  have free := coprimeOfMod one.symm isCoprime_one_left
  have nz : a ≠ 0 := by
    intro eq
    have bad := Int.isUnit_iff.mp (free.symm.isUnit_of_dvd (eq ▸ dvd_zero _))
    omega
  have absUnit : IsCoprime C (a.natAbs : ℤ) :=
    cop.symm.of_isCoprime_of_dvd_right (Int.natAbs_dvd.mpr (dvd_refl _))
  have both : IsCoprime C ((N*a.natAbs : ℕ) : ℤ) := by simpa using unit.mul_right absUnit
  obtain ⟨c, big, pc, mod⟩ := Nat.forall_exists_prime_gt_and_zmodEq
    (4*N+b) (Nat.mul_ne_zero (by omega) (Int.natAbs_ne_zero.mpr nz)) both
  have move : C ≡ c [ZMOD (N : ℤ)*a] := mod.symm.of_dvd (by
    rw [Nat.cast_mul]
    exact mul_dvd_mul_left _ (Int.dvd_natAbs.mpr (dvd_refl _)))
  have clean := primeAvoids (x := 4*(N : ℤ)) pc (by omega) (by omega)
  have split : IsCoprime ((4*N : ℕ) : ℤ) (c : ℤ) := by simpa using clean
  have ac := (coprimeOfMod (move.of_mul_left _) cop.symm).symm
  obtain ⟨A, more, pa, a4, am⟩ := splitPrime (by positivity) (by omega) split
    isCoprime_one_left ac c
  have a4' : (A : ℤ) ≡ 1 [ZMOD 4*(N : ℤ)] := by simpa using a4
  have residue : A % 4 = 1 := by
    have h := a4'.of_mul_right _
    unfold Int.ModEq at h
    omega
  have eq := a4'.of_mul_left _
  have path := (Cross.start.bottom move).top (merge clean.of_mul_left_right
    (eq.trans one.symm) am).symm
  exact ⟨c, A, big, pc, more, pa, residue, eq, path⟩

private theorem chooseMiddle (level : 1 < N) (cp : c.Prime) (big : 4*N < c)
    (ap : A.Prime) (large : c < A) (sign : ε = 1 ∨ ε = -1) :
    ∃ R : ℕ, A+1 < R ∧ R.Prime ∧ R.Coprime (2*(N*c)) ∧
      (R : ℤ) ≡ ε*c [ZMOD (N : ℤ)*A] := by
  have np : 0 < N := by omega
  have ap' := ap.pos
  have cp' := cp.pos
  have clean := (primeAvoids (x := N) cp (by omega) (by omega)).symm
  have more := primeAvoids (x := c) ap (by omega) (by omega)
  have unit : IsCoprime (ε*c) ((N*A : ℕ) : ℤ) := by
    rw [Nat.cast_mul]
    exact (signUnit sign _).mul_left (clean.mul_right more)
  obtain ⟨R, size, prime, eq⟩ := Nat.forall_exists_prime_gt_and_zmodEq
    (A+1+2*(N*c)) (by positivity) unit
  have cop := prime.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (show 0 < 2*(N*c) by positivity) (by omega))
  exact ⟨R, by omega, prime, cop, by simpa using eq⟩

private theorem finish (past : Cross N a C A (ε*R)) (first : (A : ℤ) ≡ 1 [ZMOD (N : ℤ)])
    (sign : ε = 1 ∨ ε = -1) (ra : ε*R ≡ c [ZMOD (N : ℤ)])
    (nr : IsCoprime (N : ℤ) (R : ℤ))
    {Q B : ℤ} (pm : (P : ℤ) ≡ -1 [ZMOD (N : ℤ)*c]) (pr : (P : ℤ) ≡ -(A : ℤ) [ZMOD (R : ℤ)])
    (qm : Q ≡ 1 [ZMOD (N : ℤ)*c]) (pq : ε*R ≡ (c : ℤ)*Q [ZMOD (P : ℤ)])
    (final : -(P : ℤ) ≡ B [ZMOD Q]) (period : B ≡ 1 [ZMOD (N : ℤ)*c]) :
    Cross N a C B (c*Q) := by
  have pR : (A : ℤ) ≡ -(P : ℤ) [ZMOD ε*R] := by
    rcases sign with pos | neg
    · simpa [pos] using pr.neg.symm
    · simpa [neg, Int.modEq_neg] using pr.neg.symm
  have pOne : -(P : ℤ) ≡ 1 [ZMOD (N : ℤ)*c] := by simpa using pm.neg
  have es := (signUnit sign (N : ℤ)).symm.mul_right nr
  have left := past.top (merge es (first.trans (pOne.of_mul_right _).symm) pR)
  have np := (coprimeOfMod (pOne.of_mul_right _).symm isCoprime_one_left).symm
  have cQ : (c : ℤ)*Q ≡ c [ZMOD (N : ℤ)] := by
    simpa using (qm.of_mul_right _).mul_left (c : ℤ)
  have right := left.bottom (merge np (ra.trans cQ.symm) (Int.modEq_neg.mpr pq))
  have nq := (coprimeOfMod qm.symm isCoprime_one_left).symm
  exact right.top (by rw [← mul_assoc]; exact merge nq (pOne.trans period.symm) final)

/-- From any primitive pair of residues (1,unit), a symmetric shear
path reaches a positive power of b in the first coordinate. -/
theorem crossPower (sieve : SquareSieve) (level : 1 < N) (base : 1 < b)
    (free : IsCoprime (b : ℤ) (N : ℤ))
    (one : a ≡ 1 [ZMOD (N : ℤ)]) (cop : IsCoprime a C) (unit : IsCoprime C (N : ℤ)) :
    ∃ (t : ℕ) (y : ℤ), Cross N a C ((b : ℤ)^t) y ∧ (b : ℤ)^t ≡ 1 [ZMOD (N : ℤ)] := by
  obtain ⟨c, A, big, cp, large, ap, a4, first, left⟩ := opening level base one cop unit
  let : Fact c.Prime := ⟨cp⟩
  let : Fact A.Prime := ⟨ap⟩
  let ε := legendreSym A c
  have sign : ε = 1 ∨ ε = -1 := chiSign (primeAvoids ap (by omega) (by omega))
  obtain ⟨R, more, rp, clean, ra⟩ := chooseMiddle level cp (by omega) ap large sign
  let : Fact R.Prime := ⟨rp⟩
  have aim : (c : ℤ) ≡ ε*R [ZMOD (N : ℤ)*A] := by
    simpa only [signTwice sign] using (ra.mul_left ε).symm
  have target := primeAvoids (x := -(A : ℤ)) rp (by omega) (by omega)
  have avoids := primeAvoids (x := -(A : ℤ)-1) rp (by omega) (by omega)
  let M := N*c
  have mp : 0 < M := Nat.mul_pos (by omega) cp.pos
  have live := Nat.totient_pos.mpr mp
  have nr : IsCoprime (N : ℤ) (R : ℤ) := by
    simpa using (clean.of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right N c) 2)).symm
  have good : IsCoprime (b : ℤ) (M : ℤ) := by
    rw [show (M : ℤ) = (N : ℤ)*c by simp [M]]
    exact free.mul_right (primeAvoids cp (by omega) (by omega))
  have period : (b : ℤ)^M.totient ≡ 1 [ZMOD (M : ℤ)] := by
    have nat : b.Coprime M := by simpa using good
    simpa using Int.natCast_modEq_iff.mpr (Nat.ModEq.pow_totient nat)
  obtain ⟨P, Q, r, t, _, _, _, pm, pr, qm, _, pq, last⟩ :=
    transfer sieve mp base live rp.pos clean target avoids (-1) 1 (by decide) one_ne_zero
      (by simp : (1 : ℤ)*(b : ℤ)^0 ≠ -1)
      (fun P Q => ε*R ≡ (c : ℤ)*Q [ZMOD (P : ℤ)])
      (fun P hp p3 mod h => @ratioSquare A c R P ε _ _ _ ⟨hp⟩ a4 (by omega) (by omega)
        p3 rfl sign (ra.of_mul_left _) h (by
          have m : (P : ℤ) ≡ -1 [ZMOD (N : ℤ)*c] := by simpa [M] using mod
          exact m.of_mul_left _))
  have hit : -(P : ℤ) ≡ (b : ℤ)^(M.totient*r) [ZMOD Q] := by simpa using last 0
  have endTag : (b : ℤ)^(M.totient*r) ≡ 1 [ZMOD (N : ℤ)*c] := by
    rw [pow_mul]
    simpa [M] using period.pow r
  exact ⟨_, _, finish (left.bottom aim) first sign (aim.of_mul_right _).symm nr
    (by simpa [M] using pm) pr (by simpa [M] using qm) pq hit endTag, endTag.of_mul_right _⟩

end MatrixMortality.PowerSlice
