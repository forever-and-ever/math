import MatrixMortality.TransitSigns

/-!
# Four prescribed changes of denominator

The two fixed anchors flank a sieve prime. A factor of the first
anchor is chosen afterwards, so the last constraint to solve is
local lifting at a packet of odd primes.
-/

namespace MatrixMortality.Transit

open PowerSlice
open scoped NumberTheorySymbols

variable {L r s A C D a j : ℕ} {x y δ : ℤ}

theorem period {m b h : ℕ} (unit : IsCoprime (b : ℤ) (m : ℤ)) (step : m.totient ∣ h) :
    (b : ℤ)^h ≡ 1 [ZMOD (m : ℤ)] := by
  obtain ⟨k, hk⟩ := step
  have cop : b.Coprime m := by simpa using unit
  rw [hk, pow_mul]
  simpa using Int.natCast_modEq_iff.mpr ((Nat.ModEq.pow_totient cop).pow k)

private theorem anchors (lp : 0 < L) (rp : 0 < r) (sp : 0 < s)
    (rl : IsCoprime (r : ℤ) (L : ℤ)) (sl : IsCoprime (s : ℤ) (L : ℤ))
    (xr : IsCoprime x (r : ℤ)) (ys : IsCoprime y (s : ℤ))
    (unit : IsCoprime δ (L : ℤ)) (bound : ℕ) :
    ∃ D A C : ℕ, r+s+L < D ∧ D.Prime ∧ (D : ℤ) ≡ -(r : ℤ) [ZMOD (L : ℤ)] ∧
      D+r+s+2*(L*r*D)+bound < A ∧ A.Prime ∧ (A : ℤ) ≡ δ*r [ZMOD (L : ℤ)] ∧
      (A : ℤ) ≡ x [ZMOD (r : ℤ)] ∧ A < C ∧ C.Prime ∧
      (C : ℤ) ≡ δ*r [ZMOD (L : ℤ)] ∧ (C : ℤ) ≡ -y [ZMOD (s : ℤ)] ∧
      (C : ℤ) ≡ -(A : ℤ) [ZMOD (D : ℤ)] := by
  obtain ⟨D, ld, pd, dl⟩ :=
    Nat.forall_exists_prime_gt_and_zmodEq (r+s+L) lp.ne' rl.neg_left
  obtain ⟨A, la, pa, al, ar⟩ := splitPrime lp rp rl.symm (unit.mul_left rl) xr
    (D+r+s+2*(L*r*D)+bound)
  obtain ⟨z, zl, zs⟩ := crt sl.symm (δ*r) (-y)
  have free : IsCoprime z ((L*s : ℕ) : ℤ) := by
    rw [Nat.cast_mul]
    exact (coprimeOfMod zl.symm (unit.mul_left rl)).mul_right (coprimeOfMod zs.symm ys.neg_left)
  have apart : IsCoprime ((L*s : ℕ) : ℤ) (D : ℤ) := by
    rw [Nat.cast_mul]
    exact (primeAvoids (x := L) pd (by omega) (by omega)).mul_left
      (primeAvoids pd (by omega) (by omega))
  have ad : IsCoprime (A : ℤ) (D : ℤ) := (primeAvoids pa (by omega) (by omega)).symm
  obtain ⟨C, lc, pc, cz, cd⟩ := splitPrime (Nat.mul_pos lp sp) pd.pos apart free ad.neg_left A
  have pair : (C : ℤ) ≡ z [ZMOD (L : ℤ)*s] := by simpa using cz
  exact ⟨D, A, C, ld, pd, dl, la, pa, al, ar, lc, pc, (pair.of_mul_right _).trans zl,
    (pair.of_mul_left _).trans zs, cd⟩

private theorem sieveClass (pa : A.Prime) (pc : C.Prime) (rp : 0 < r) (sp : 0 < s)
    (dp : 0 < D) (la : D+r+s < A) (lc : A < C) :
    ∃ u : ℤ, IsCoprime u ((A*C : ℕ) : ℤ) ∧ IsCoprime (u-1) ((A*C : ℕ) : ℤ) ∧
      ∀ P : ℕ, (P : ℤ) ≡ u [ZMOD ((A*C : ℕ) : ℤ)] →
        -(D : ℤ)*P ≡ r [ZMOD (A : ℤ)] ∧ -(D : ℤ)*P ≡ s [ZMOD (C : ℤ)] := by
  have clean : IsCoprime (A : ℤ) (C : ℤ) := primeAvoids pc (by omega) (by omega)
  have da : IsCoprime (-(D : ℤ)) (A : ℤ) := primeAvoids pa (by omega) (by omega)
  have dc : IsCoprime (-(D : ℤ)) (C : ℤ) := primeAvoids pc (by omega) (by omega)
  obtain ⟨i, ai, left, prev⟩ := normalize (z := r) da
    (primeAvoids pa (by omega) (by omega)) (primeAvoids pa (by omega) (by omega))
  obtain ⟨k, ck, right, next⟩ := normalize (z := s) dc
    (primeAvoids pc (by omega) (by omega)) (primeAvoids pc (by omega) (by omega))
  obtain ⟨u, ui, uk⟩ := crt clean i k
  simp only [Nat.cast_mul]
  refine ⟨u, (coprimeOfMod ui.symm left).mul_right (coprimeOfMod uk.symm right),
    (coprimeOfMod (ui.symm.sub (Int.ModEq.refl _)) prev).mul_right
      (coprimeOfMod (uk.symm.sub (Int.ModEq.refl _)) next), ?_⟩
  intro P hp
  exact ⟨(((hp.of_mul_right _).trans ui).mul_left _).trans ai,
    (((hp.of_mul_left _).trans uk).mul_left _).trans ck⟩

/-- The first, second and third intermediate denominators are A, B, C
respectively. Only the first crossing needs a nontrivial power residue. -/
theorem four (sieve : SquareSieve) (base : 1 < a) (lp : 0 < L) (level : 4 ∣ L)
    (rp : 0 < r) (sp : 0 < s) (rl : IsCoprime (r : ℤ) (L : ℤ))
    (sl : IsCoprime (s : ℤ) (L : ℤ)) (rs : (r : ℤ) ≡ s [ZMOD (L : ℤ)])
    (xr : IsCoprime x (r : ℤ)) (ys : IsCoprime y (s : ℤ)) (same : J(x | r) = J(y | s))
    (unit : IsCoprime δ (L : ℤ)) (jp : 0 < j) (bound : ℕ) :
    ∃ A B C : ℕ, bound < A ∧ 0 < B ∧ 0 < C ∧
      (A : ℤ) ≡ δ*r [ZMOD (L : ℤ)] ∧ (B : ℤ) ≡ r [ZMOD (L : ℤ)] ∧
      (C : ℤ) ≡ δ*r [ZMOD (L : ℤ)] ∧ (A : ℤ) ≡ x [ZMOD (r : ℤ)] ∧
      (C : ℤ) ≡ -(A : ℤ) [ZMOD (B : ℤ)] ∧ (s : ℤ) ≡ -(B : ℤ) [ZMOD (C : ℤ)] ∧
      -(C : ℤ) ≡ y [ZMOD (s : ℤ)] ∧
      ∀ threshold : ℕ, ∃ h : ℕ, threshold ≤ h ∧ j ∣ h ∧
        (B : ℤ) ≡ -(a : ℤ)^h * r [ZMOD (A : ℤ)] := by
  obtain ⟨D, A, C, ld, pd, dl, la, pa, al, ar, lc, pc, cl, cs, cd⟩ :=
    anchors lp rp sp rl sl xr ys unit (bound+a)
  let : Fact A.Prime := ⟨pa⟩
  let : Fact C.Prime := ⟨pc⟩
  let M := L*r*D
  have dp := pd.pos
  have ap := pa.pos
  have cp := pc.pos
  have mp : 0 < M := Nat.mul_pos (Nat.mul_pos lp rp) dp
  have clean : (A*C).Coprime (2*M) := by
    have less : 2*M < A := by unfold M; omega
    have pos : 0 < 2*M := by omega
    exact (pa.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos less)).mul_left
      (pc.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos (by omega)))
  obtain ⟨u, good, better, pins⟩ := sieveClass pa pc rp sp dp (by omega) lc
  have low : (4 : ℤ) ∣ (L : ℤ) := by exact_mod_cast level
  have ro : Odd r := Nat.coprime_two_right.mp (by
    have cop : r.Coprime L := by simpa using rl
    exact cop.of_dvd_right (dvd_trans (by decide : 2 ∣ 4) level))
  have so : Odd s := Nat.coprime_two_right.mp (by
    have cop : s.Coprime L := by simpa using sl
    exact cop.of_dvd_right (dvd_trans (by decide : 2 ∣ 4) level))
  have r4 : r % 4 = s % 4 := by
    have h := rs.of_dvd low
    unfold Int.ModEq at h
    omega
  have a4 : A % 4 = C % 4 := by
    have h := (al.trans cl.symm).of_dvd low
    unfold Int.ModEq at h
    omega
  have ds := (dl.trans rs.neg).of_dvd low
  have da : IsCoprime (D : ℤ) (A : ℤ) := primeAvoids pa (by omega) (by omega)
  have dc : IsCoprime (D : ℤ) (C : ℤ) := primeAvoids pc (by omega) (by omega)
  let goal := fun (P : ℕ) (Q : ℤ) => (A : ℤ)*Q ≡ -(C : ℤ) [ZMOD (P : ℤ)]
  have square : ∀ P : ℕ, ∀ hp : P.Prime, P % 4 = 3 →
      (P : ℤ) ≡ u [ZMOD ((A*C : ℕ) : ℤ)] →
      ∃ z : ℤ, @legendreSym P ⟨hp⟩ z = 1 ∧ ∀ Q, z ≡ Q [ZMOD (P : ℤ)] → goal P Q := by
    intro P hp p3 pu
    let : Fact P.Prime := ⟨hp⟩
    have pAC := (coprimeOfMod pu.symm good).symm
    have pA : IsCoprime (A : ℤ) (P : ℤ) :=
      pAC.of_isCoprime_of_dvd_left (by rw [Nat.cast_mul]; exact dvd_mul_right ..)
    have prepared := middleSquare ro so (pa.eq_two_or_odd'.resolve_left (by omega))
      (pc.eq_two_or_odd'.resolve_left (by omega)) (pd.eq_two_or_odd'.resolve_left (by omega))
      r4 a4 ds da dc xr ar cs cd same p3 (pins P pu).1 (pins P pu).2
    exact ratio pA prepared
  obtain ⟨P, Q, i, t, pp, qp, tp, pm, pu, qm, qac, win, power⟩ :=
    transfer sieve mp base (Nat.mul_pos jp (Nat.totient_pos.mpr ap)) (Nat.mul_pos ap cp)
      clean good better (-(D : ℤ)) (r : ℤ) (by omega) (by omega)
      (by rw [pow_zero, mul_one]; omega : (r : ℤ) * (a : ℤ)^0 ≠ -(D : ℤ)) goal square
  have pm' : (P : ℤ) ≡ -1 [ZMOD (L : ℤ)*r*D] := by simpa [M] using pm
  have qm' : Q ≡ 1 [ZMOD (L : ℤ)*r*D] := by simpa [M] using qm
  have qa : IsCoprime (A : ℤ) Q :=
    qac.symm.of_isCoprime_of_dvd_left (by rw [Nat.cast_mul]; exact dvd_mul_right ..)
  have part : IsCoprime (D : ℤ) (P : ℤ) :=
    (coprimeOfMod (pm'.of_mul_left _).symm isCoprime_one_left.neg_left).symm
  have aq : (A : ℤ)*Q ≡ -(C : ℤ) [ZMOD (D : ℤ)*P] := by
    have ah : (A : ℤ)*Q ≡ A [ZMOD (D : ℤ)] := by simpa using (qm'.of_mul_left _).mul_left (A : ℤ)
    exact merge part (ah.trans (by simpa using cd.neg.symm)) win
  have matchA := (qm'.of_mul_right _).mul_left (A : ℤ)
  have qnat : (Q.toNat : ℤ) = Q := Int.toNat_of_nonneg qp.le
  refine ⟨A*Q.toNat, D*P, C, ?_, Nat.mul_pos dp pp, cp, ?_, ?_, cl, ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le (by omega : bound < A) (Nat.le_mul_of_pos_right A (by omega))
  · simpa [qnat] using (matchA.of_mul_right _).trans (by simpa using al :
      (A : ℤ)*1 ≡ δ*r [ZMOD (L : ℤ)])
  · simpa using dl.mul ((pm'.of_mul_right _).of_mul_right _)
  · simpa [qnat] using (matchA.of_mul_left _).trans (by simpa using ar :
      (A : ℤ)*1 ≡ x [ZMOD (r : ℤ)])
  · simpa [qnat] using aq.neg.symm
  · simpa using (pins P pu).2.symm
  · simpa using cs.neg
  · intro threshold
    let h := j * A.totient * (i + t*threshold)
    have high : threshold ≤ h := by
      have h1 := Nat.le_mul_of_pos_left threshold tp
      have h2 := Nat.le_mul_of_pos_left (i + t*threshold) (Nat.mul_pos jp (Nat.totient_pos.mpr ap))
      exact h1.trans ((Nat.le_add_left _ _).trans h2)
    have div : j ∣ h := dvd_mul_of_dvd_left (dvd_mul_right ..) _
    have neutral := period (b := a) (m := A) (h := h)
      (primeAvoids pa (by omega) (by omega)) (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
    have left : -(D : ℤ)*P ≡ (r : ℤ)*(a : ℤ)^h [ZMOD (A : ℤ)] :=
      (pins P pu).1.trans (by simpa using (neutral.mul_left (r : ℤ)).symm)
    have right : -(D : ℤ)*P ≡ (r : ℤ)*(a : ℤ)^h [ZMOD Q] := by
      simpa [h] using power threshold
    refine ⟨h, high, div, ?_⟩
    simpa [qnat, mul_comm (r : ℤ)] using (merge qa left right).neg

end MatrixMortality.Transit
