import MatrixMortality.TransitWeights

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

/-- Four independently tagged crossings with the rational square
u.val/v.val multiplying each outgoing mark. -/
theorem weave (sieve : SquareSieve) (u v : Weight L) {α β γ : ℤ}
    (base : 1 < a) (lp : 0 < L) (level : 4 ∣ L)
    (rp : 0 < r) (sp : 0 < s) (rl : IsCoprime (r : ℤ) (L : ℤ))
    (sl : IsCoprime (s : ℤ) (L : ℤ)) (rs : (r : ℤ) ≡ s [ZMOD 4])
    (xr : IsCoprime x (r : ℤ)) (ys : IsCoprime y (s : ℤ)) (same : J(x | r) = J(y | s))
    (ua : IsCoprime α (L : ℤ)) (ub : IsCoprime β (L : ℤ)) (uc : IsCoprime γ (L : ℤ))
    (ag : α ≡ γ [ZMOD 4]) (bs : β ≡ s [ZMOD 4]) (jp : 0 < j) (bound : ℕ) :
    ∃ A B C : ℕ, bound < A ∧ 0 < B ∧ 0 < C ∧
      (A : ℤ) ≡ α [ZMOD (L : ℤ)] ∧ (B : ℤ) ≡ β [ZMOD (L : ℤ)] ∧
      (C : ℤ) ≡ γ [ZMOD (L : ℤ)] ∧ (A : ℤ) ≡ x [ZMOD (r : ℤ)] ∧
      v.val*C ≡ -(u.val*A) [ZMOD (B : ℤ)] ∧ v.val*s ≡ -(u.val*B) [ZMOD (C : ℤ)] ∧
      -(u.val*C) ≡ v.val*y [ZMOD (s : ℤ)] ∧
      ∀ threshold : ℕ, ∃ h : ℕ, threshold ≤ h ∧ j ∣ h ∧
        v.val*B ≡ -(u.val*r)*(a : ℤ)^h [ZMOD (A : ℤ)] := by
  obtain ⟨D, A, C, ld, pd, dl, la, pa, al, ar, lc, pc, cl, cs, cd, highA, largeA⟩ :=
    u.anchors v lp rp sp rl sl xr ys ua ub uc (bound+a)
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
  obtain ⟨z₀, good, better, pins⟩ := u.sieveClass v pa pc rp sp dp lc highA largeA
  have low : (4 : ℤ) ∣ (L : ℤ) := by exact_mod_cast level
  have ro : Odd r := Nat.coprime_two_right.mp (by
    have cop : r.Coprime L := by simpa using rl
    exact cop.of_dvd_right (dvd_trans (by decide : 2 ∣ 4) level))
  have so : Odd s := Nat.coprime_two_right.mp (by
    have cop : s.Coprime L := by simpa using sl
    exact cop.of_dvd_right (dvd_trans (by decide : 2 ∣ 4) level))
  have r4 : r % 4 = s % 4 := by
    have mod : (r : ℤ) % 4 = (s : ℤ) % 4 := rs
    omega
  have a4 : A % 4 = C % 4 := by
    have mod := ((al.of_dvd low).trans ag).trans (cl.of_dvd low).symm
    unfold Int.ModEq at mod
    omega
  have ds := (dl.of_dvd low).trans bs.neg
  have da : IsCoprime (D : ℤ) (A : ℤ) := primeAvoids pa (by omega) (by omega)
  have dc : IsCoprime (D : ℤ) (C : ℤ) := primeAvoids pc (by omega) (by omega)
  let goal := fun (P : ℕ) (Q : ℤ) => u.val*A*Q ≡ -(v.val*C) [ZMOD (P : ℤ)]
  have square : ∀ P : ℕ, ∀ hp : P.Prime, P % 4 = 3 → IsCoprime (P : ℤ) (M : ℤ) →
      (P : ℤ) ≡ z₀ [ZMOD ((A*C : ℕ) : ℤ)] →
      ∃ z : ℤ, @legendreSym P ⟨hp⟩ z = 1 ∧ ∀ Q, z ≡ Q [ZMOD (P : ℤ)] → goal P Q := by
    intro P hp p3 pm pu
    let : Fact P.Prime := ⟨hp⟩
    have pAC := (coprimeOfMod pu.symm good).symm
    have pA : IsCoprime (A : ℤ) (P : ℤ) :=
      pAC.of_isCoprime_of_dvd_left (by rw [Nat.cast_mul]; exact dvd_mul_right ..)
    have pL : IsCoprime (P : ℤ) (L : ℤ) := pm.of_isCoprime_of_dvd_right (by
      unfold M
      rw [Nat.cast_mul, Nat.cast_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_right ..) _)
    have prepared := middleSquare ro so (pa.eq_two_or_odd'.resolve_left (by omega))
      (pc.eq_two_or_odd'.resolve_left (by omega)) (pd.eq_two_or_odd'.resolve_left (by omega))
      r4 a4 ds da dc xr ar (u.erase v sl cs) (v.erase u (coprimeOfMod dl.symm ub.neg_left) cd)
      same p3 (v.erase u (coprimeOfMod al.symm ua) (pins P pu).1)
      (u.erase v (coprimeOfMod cl.symm uc) (pins P pu).2)
    exact ratio ((u.unit pL).mul_left pA) (u.boost v pL prepared)
  have leftPos := mul_pos u.positive (Int.natCast_pos.mpr rp)
  have rightNeg := mul_neg_of_pos_of_neg v.positive (neg_neg_of_pos (Int.natCast_pos.mpr dp))
  obtain ⟨P, Q, i, t, pp, qp, tp, pm, pu, qm, qac, win, power⟩ :=
    transfer sieve mp base (Nat.mul_pos jp (Nat.totient_pos.mpr ap)) (Nat.mul_pos ap cp)
      clean good better (v.val*(-(D : ℤ))) (u.val*r) rightNeg.ne leftPos.ne'
      (by rw [pow_zero, mul_one]; omega : u.val*r*(a : ℤ)^0 ≠ v.val*(-(D : ℤ))) goal
      (fun P hp sign mod => square P hp sign (coprimeOfMod mod.symm isCoprime_one_left.neg_left))
  have pm' : (P : ℤ) ≡ -1 [ZMOD (L : ℤ)*r*D] := by simpa [M] using pm
  have qm' : Q ≡ 1 [ZMOD (L : ℤ)*r*D] := by simpa [M] using qm
  have qa : IsCoprime (A : ℤ) Q :=
    qac.symm.of_isCoprime_of_dvd_left (by rw [Nat.cast_mul]; exact dvd_mul_right ..)
  have part : IsCoprime (D : ℤ) (P : ℤ) :=
    (coprimeOfMod (pm'.of_mul_left _).symm isCoprime_one_left.neg_left).symm
  have aq : u.val*A*Q ≡ -(v.val*C) [ZMOD (D : ℤ)*P] := by
    have ah : u.val*A*Q ≡ u.val*A [ZMOD (D : ℤ)] := by
      simpa using (qm'.of_mul_left _).mul_left (u.val*A)
    exact merge part (ah.trans (by simpa using cd.neg.symm)) win
  have matchA := (qm'.of_mul_right _).mul_left (A : ℤ)
  have qnat : (Q.toNat : ℤ) = Q := Int.toNat_of_nonneg qp.le
  refine ⟨A*Q.toNat, D*P, C, ?_, Nat.mul_pos dp pp, cp, ?_, ?_, cl, ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le (by omega : bound < A) (Nat.le_mul_of_pos_right A (by omega))
  · simpa [qnat] using ((matchA.of_mul_right _).trans (by simpa using al :
      (A : ℤ)*1 ≡ α [ZMOD (L : ℤ)]))
  · simpa using dl.mul ((pm'.of_mul_right _).of_mul_right _)
  · simpa [qnat] using (matchA.of_mul_left _).trans (by simpa using ar :
      (A : ℤ)*1 ≡ x [ZMOD (r : ℤ)])
  · simpa [qnat, mul_assoc] using aq.neg.symm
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
    have left : v.val*(-(D : ℤ)*P) ≡ u.val*r*(a : ℤ)^h [ZMOD (A : ℤ)] :=
      (pins P pu).1.trans (by simpa using (neutral.mul_left (u.val*r)).symm)
    have right : v.val*(-(D : ℤ)*P) ≡ u.val*r*(a : ℤ)^h [ZMOD Q] := by
      simpa [h, mul_assoc] using power threshold
    refine ⟨h, high, div, ?_⟩
    simpa [qnat] using (merge qa left right).neg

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
  have low := rs.of_dvd (show (4 : ℤ) ∣ L by exact_mod_cast level)
  have hit := weave sieve (Weight.one L) (Weight.one L) base lp level rp sp rl sl low
    xr ys same (unit.mul_left rl) rl (unit.mul_left rl) (Int.ModEq.refl _) low jp bound
  simpa [Weight.one, Weight.val, mul_comm (r : ℤ) ((a : ℤ)^_)] using hit

end MatrixMortality.Transit
