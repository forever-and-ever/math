import MatrixMortality.TransitSieve

/-!
# A small coordinate against a large coordinate

After clearing fixed denominators the two fractions are h/a and
b/(c R). The square condition on the latter comes from the class of
the former modulo the anchor R. The sieve chooses Q, then a product C,
then an unbounded denominator exponent j. The anchor T carries the
other end's fixed residues.
-/

namespace MatrixMortality.PrimeBridge

open PowerSlice

variable {M R T m p : ℕ} {x c b a h : ℤ}

private theorem square [Fact R.Prime] {Q : ℕ} [Fact Q.Prime] (r2 : R ≠ 2)
    (odd : Q % 4 = 3) (pin : (Q : ℤ) ≡ x [ZMOD (R : ℤ)])
    (unit : IsCoprime (c*R) (Q : ℤ))
    (matchSign : legendreSym Q (c*b) = legendreSym R (-x)) :
    ∃ z : ℤ, legendreSym Q z = 1 ∧
      ∀ C : ℤ, z ≡ C [ZMOD (Q : ℤ)] → c*R*C ≡ b [ZMOD (Q : ℤ)] := by
  have same : legendreSym Q R = legendreSym R (-x) :=
    (chiFlip odd r2).trans (chiMod pin.neg)
  have sq := sq_eq_one_iff.mpr
    (chiSign unit.of_mul_left_right : legendreSym Q R = 1 ∨ legendreSym Q R = -1)
  have target : legendreSym Q (-(c*R)*(-b)) = 1 := by
    rw [show -(c*R)*(-b) = c*b*R by ring, legendreSym.mul, matchSign, ← same, ← pow_two, sq]
  simpa only [neg_neg] using Transit.ratio unit target

/-- Solve both divisibility requirements together. M contains the
fixed congruences, m the part where p must be a unit. The hypothesis
on the sign records the choice of R, not a condition on C or j. -/
theorem crossing (sieve : SquareSieve) [hr : Fact R.Prime]
    (level : 0 < M) (base : 1 < p) (clean : R.Coprime (2*M))
    (primeTo : IsCoprime (p : ℤ) ((m*R : ℕ) : ℤ)) (mp : 0 < m)
    (anchor : T ∣ M) (support : c ∣ (M : ℤ))
    (first : IsCoprime x (R : ℤ)) (second : IsCoprime (x-1) (R : ℤ))
    (hit : a*x ≡ h [ZMOD (R : ℤ)]) (fixed : c*R ≡ b [ZMOD (T : ℤ)])
    (nz : a ≠ 0) (live : h ≠ 0) (different : h ≠ a)
    (sign : ∀ Q : ℕ, ∀ hq : Q.Prime, Q % 4 = 3 →
      (Q : ℤ) ≡ -1 [ZMOD (M : ℤ)] → (Q : ℤ) ≡ x [ZMOD (R : ℤ)] →
      @legendreSym Q ⟨hq⟩ (c*b) = legendreSym R (-x)) (bound : ℕ) :
    ∃ (Q : ℕ) (C : ℤ) (j : ℕ), 0 < Q ∧ 0 < C ∧ bound ≤ j ∧
      (Q : ℤ) ≡ -1 [ZMOD (M : ℤ)] ∧ C ≡ 1 [ZMOD (M : ℤ)] ∧
      (p : ℤ)^j ≡ 1 [ZMOD (m : ℤ)] ∧
      c*R*C ≡ b [ZMOD (T : ℤ)*Q] ∧ a*Q ≡ h*(p : ℤ)^j [ZMOD (R : ℤ)*C] := by
  have rp := hr.out.pos
  have r2 : R ≠ 2 := fun eq => by
    have cop := clean.of_dvd_right (dvd_mul_right 2 M)
    rw [eq] at cop
    exact (by decide : ¬ Nat.Coprime 2 2) cop
  let want := fun Q : ℕ => fun C : ℤ => c*R*C ≡ b [ZMOD (Q : ℤ)]
  have pin (Q : ℕ) (hq : Q.Prime) (odd : Q % 4 = 3)
      (qm : (Q : ℤ) ≡ -1 [ZMOD (M : ℤ)]) (qr : (Q : ℤ) ≡ x [ZMOD (R : ℤ)]) :
      ∃ z : ℤ, @legendreSym Q ⟨hq⟩ z = 1 ∧ ∀ C, z ≡ C [ZMOD (Q : ℤ)] → want Q C := by
    have cm := (coprimeOfMod qm.symm isCoprime_one_left.neg_left).symm
    have cr := (coprimeOfMod qr.symm first).symm
    let : Fact Q.Prime := ⟨hq⟩
    exact square r2 odd qr ((cm.of_isCoprime_of_dvd_left support).mul_left cr)
      (sign Q hq odd qm qr)
  have tp := Nat.totient_pos.mpr (Nat.mul_pos mp rp)
  obtain ⟨Q, C, r, t, qp, cp, pos, qm, qr, cm, cr, atQ, atC⟩ :=
    transfer sieve level base tp rp clean first second a h nz live
      (by simpa using different : h*(p : ℤ)^0 ≠ a) want pin
  let j := (m*R).totient*(r+t*bound)
  have high : bound ≤ j := (Nat.le_mul_of_pos_left bound pos).trans
    ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ tp))
  have neutral : (p : ℤ)^j ≡ 1 [ZMOD (m : ℤ)*R] := by
    simpa only [Nat.cast_mul] using Transit.period (m := m*R) (b := p) (h := j)
      primeTo (dvd_mul_right ..)
  have td : (T : ℤ) ∣ M := by exact_mod_cast anchor
  have tq := (coprimeOfMod qm.symm isCoprime_one_left.neg_left).symm.of_isCoprime_of_dvd_left td
  have atT : c*R*C ≡ b [ZMOD (T : ℤ)] := by
    simpa using ((cm.of_dvd td).mul_left (c*R)).trans (by simpa using fixed :
      c*R*1 ≡ b [ZMOD (T : ℤ)])
  have atR : a*Q ≡ h*(p : ℤ)^j [ZMOD (R : ℤ)] := by
    have term : h*(p : ℤ)^j ≡ h [ZMOD (R : ℤ)] := by
      simpa using (neutral.of_mul_left _).mul_left h
    exact ((qr.mul_left a).trans hit).trans term.symm
  exact ⟨Q, C, j, qp, cp, high, qm, cm, neutral.of_mul_right _, merge tq atT atQ,
    merge cr.symm atR (by simpa only [zero_add] using atC bound)⟩

end MatrixMortality.PrimeBridge
