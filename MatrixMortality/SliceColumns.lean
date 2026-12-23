import MatrixMortality.SliceSigns

/-!
# Steering the first column of a modular matrix

We store (a, C) for a first column (a, NC). Only left multiplication
by powers of the two integral shears is allowed. The index counts
shear powers, not individual copies of the generators.
-/

namespace MatrixMortality.PowerSlice

/-- Every progression of positive exponents contains an entire
subprogression with the indicated property. -/
def Pervasive (f : ℕ → Prop) : Prop :=
  ∀ j s : ℕ, 0 < j → 0 < s → ∃ r t : ℕ, 0 < t ∧ ∀ k : ℕ, f (j + s * (r + t*k))

/-- A sequence of shear powers starting at (a, NC). -/
inductive Walk (N : ℕ) (a C : ℤ) : ℕ → ℤ → ℤ → Prop where
  | start : Walk N a C 0 a C
  | top {i : ℕ} {x y z : ℤ} (past : Walk N a C i x y) (move : x ≡ z [ZMOD (N : ℤ)*y]) :
      Walk N a C (i+1) z y
  | bottom {i : ℕ} {x y z : ℤ} (past : Walk N a C i x y) (move : y ≡ z [ZMOD x]) :
      Walk N a C (i+1) x z

variable {N b p : ℕ} {a C : ℤ}

private theorem firstStep (level : 1 < N) (cop : IsCoprime a ((N : ℤ) * C)) :
    ∃ c : ℕ, 1 < c ∧ Walk N a C 1 a c ∧ IsCoprime a ((N : ℤ) * c) ∧
      IsCoprime (4 * (N : ℤ)) (c : ℤ) := by
  have unit := cop.of_mul_right_left
  have nonzero : a ≠ 0 := by
    intro eq
    have bad := Int.isUnit_iff.mp (unit.symm.isUnit_of_dvd (eq ▸ dvd_zero _))
    omega
  have absUnit : IsCoprime C (a.natAbs : ℤ) :=
    cop.of_mul_right_right.symm.of_isCoprime_of_dvd_right (Int.natAbs_dvd.mpr (dvd_refl _))
  obtain ⟨c, large, prime, mod⟩ := Nat.forall_exists_prime_gt_and_zmodEq
    (4*N) (Int.natAbs_ne_zero.mpr nonzero) absUnit
  have step : C ≡ c [ZMOD a] := mod.symm.of_dvd (Int.dvd_natAbs.mpr (dvd_refl _))
  exact ⟨c, by omega, Walk.start.bottom step,
    unit.mul_right (coprimeOfMod step cop.of_mul_right_right.symm).symm,
    primeAvoids prime (by omega) (by omega)⟩

private theorem splitPrime {m n : ℕ} {x y : ℤ}
    (mp : 0 < m) (np : 0 < n) (cop : IsCoprime (m : ℤ) (n : ℤ))
    (mx : IsCoprime x (m : ℤ)) (ny : IsCoprime y (n : ℤ)) (bound : ℕ) :
    ∃ p : ℕ, bound < p ∧ p.Prime ∧ (p : ℤ) ≡ x [ZMOD (m : ℤ)] ∧
      (p : ℤ) ≡ y [ZMOD (n : ℤ)] := by
  obtain ⟨z, zx, zy⟩ := crt cop x y
  have unit : IsCoprime z ((m*n : ℕ) : ℤ) := by
    rw [Nat.cast_mul]
    exact (coprimeOfMod zx.symm mx).mul_right (coprimeOfMod zy.symm ny)
  obtain ⟨p, large, prime, mod⟩ := Nat.forall_exists_prime_gt_and_zmodEq
    bound (Nat.mul_pos mp np).ne' unit
  have combined : (p : ℤ) ≡ z [ZMOD (m : ℤ)*n] := by simpa only [Nat.cast_mul] using mod
  exact ⟨p, large, prime, (combined.of_mul_right _).trans zx, (combined.of_mul_left _).trans zy⟩

private theorem unitTwice (prime : p.Prime)
    (cop : IsCoprime (p : ℤ) (N : ℤ)) (large : 2 < p) : p.Coprime (2*N) := by
  have two := prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) large)
  have natCop : p.Coprime N := by simpa using cop
  exact two.mul_right natCop

/-- Five shear powers suffice to put a single column on the lower
slice for a whole progression of exponents. -/
theorem lowerColumn (sieve : SquareSieve) (level : 1 < N) (base : 1 < b)
    (cop : IsCoprime a ((N : ℤ) * C)) (one : a ≡ 1 [ZMOD (N : ℤ)]) :
    Pervasive fun j => ∃ x : ℤ, Walk N a C 5 x ((b : ℤ)^j) := by
  intro j s jp sp
  obtain ⟨c, cp, initial, unit, four⟩ := firstStep level cop
  have split : IsCoprime ((4*N : ℕ) : ℤ) (c : ℤ) := by simpa using four
  obtain ⟨A, large, prime, am, ac⟩ := splitPrime (by positivity) (by omega) split
    isCoprime_one_left.neg_left unit.of_mul_right_right.neg_left (c+1)
  let : Fact A.Prime := ⟨prime⟩
  have aligned : (A : ℤ) ≡ -1 [ZMOD 4 * (N : ℤ)] := by simpa using am
  have a3 : A % 4 = 3 := by
    have h := aligned.of_mul_right _
    unfold Int.ModEq at h
    omega
  have nOne : -(A : ℤ) ≡ 1 [ZMOD (N : ℤ)] := by simpa using (aligned.of_mul_left _).neg
  have cStep : a ≡ -(A : ℤ) [ZMOD (c : ℤ)] := by simpa using ac.neg.symm
  have top := initial.top (merge four.of_mul_left_right (one.trans nOne.symm) cStep)
  let ε := legendreSym A c
  have sign : ε = 1 ∨ ε = -1 := chiSign (primeAvoids prime (by omega) (by omega))
  have first : IsCoprime (ε * c) (A : ℤ) := by
    rcases sign with pos | neg
    · rw [pos, one_mul]
      exact primeAvoids prime (by omega) (by omega)
    · rw [neg, neg_one_mul]
      exact primeAvoids prime (by omega) (by omega)
  have second : IsCoprime (ε * c - 1) (A : ℤ) := by
    rcases sign with pos | neg
    · rw [pos, one_mul]
      exact primeAvoids prime (by omega) (by omega)
    · rw [neg, neg_one_mul]
      exact primeAvoids prime (by omega) (by omega)
  have clean := unitTwice prime (coprimeOfMod aligned.symm isCoprime_one_left.neg_left
    |>.of_mul_right_right) (by omega)
  have big : (1 : ℤ) < (b : ℤ)^j := one_lt_pow₀ (by omega) jp.ne'
  obtain ⟨P, Q, r, t, tp, pm, pa, qm, pq, final⟩ := bridge sieve (by omega) base sp
    (by omega) clean first second ε (by omega) (by omega : (b : ℤ)^j ≠ ε) (-(A : ℤ))
    (fun _ hp hit mod => @lowerSquare A _ _ ε _ ⟨hp⟩ a3 hit mod rfl sign)
  have middle : (c : ℤ) ≡ ε * P [ZMOD -(A : ℤ)] := by
    rw [Int.modEq_neg]
    simpa only [signTwice sign] using (pa.mul_left ε).symm
  have cross : IsCoprime (N : ℤ) (ε * P) :=
    (signUnit sign _).symm.mul_right (coprimeOfMod pm.symm isCoprime_one_left.neg_left).symm
  have along : -(A : ℤ) ≡ Q [ZMOD ε * P] := by
    rcases sign with pos | neg
    · simpa only [pos, one_mul] using pq
    · simpa only [neg, neg_one_mul, Int.modEq_neg] using pq
  have fourth := (top.bottom middle).top (merge cross (nOne.trans qm.symm) along)
  exact ⟨r, t, tp, fun k => ⟨Q, fourth.bottom (final k)⟩⟩

private theorem auxiliary {A K : ℕ} (prime : K.Prime) (a0 : 0 < A)
    (larger : A < K) {ε x : ℤ} (sign : ε = 1 ∨ ε = -1) (unit : IsCoprime x (A : ℤ))
    (bound : ℕ) :
    ∃ R : ℕ, bound < R ∧ R.Prime ∧ (R : ℤ) ≡ ε * x [ZMOD (A : ℤ)] ∧
      (R : ℤ) ≡ ε [ZMOD (K : ℤ)] :=
  splitPrime a0 (by omega) (primeAvoids prime (by omega) (by omega))
    ((signUnit sign _).mul_left unit) (signUnit sign _) bound

private theorem negativeResidue {A K R : ℕ} (prime : R.Prime) (ap : 0 < A)
    (kp : 0 < K) (large : A + K < R) :
    ∃ x : ℤ, -(K : ℤ) * x ≡ A [ZMOD (R : ℤ)] ∧
      IsCoprime x (R : ℤ) ∧ IsCoprime (x-1) (R : ℤ) :=
  normalize (primeAvoids prime (by omega) (by omega))
    (primeAvoids prime (by omega) (by omega)) (primeAvoids prime (by omega) (by omega))

/-- Six shear powers suffice for the upper slice. No fixed residue
of bʲ modulo N is required apart from the necessary compatibility. -/
theorem upperColumn (sieve : SquareSieve) (level : 1 < N) (base : 1 < b)
    (cop : IsCoprime a ((N : ℤ) * C)) :
    Pervasive fun j => a ≡ (b : ℤ)^j [ZMOD (N : ℤ)] →
      ∃ y : ℤ, Walk N a C 6 ((b : ℤ)^j) y := by
  intro j s _ sp
  obtain ⟨c, cp, initial, unit, -⟩ := firstStep level cop
  have ac : IsCoprime a ((N*c : ℕ) : ℤ) := by simpa using unit
  obtain ⟨A, big, primeA, modA⟩ := Nat.forall_exists_prime_gt_and_zmodEq
    (c+1) (by positivity) ac
  let : Fact A.Prime := ⟨primeA⟩
  have aa : (A : ℤ) ≡ a [ZMOD (N : ℤ) * c] := by simpa using modA
  have a4 : IsCoprime (A : ℤ) ((4 * N : ℕ) : ℤ) := by
    have four := primeAvoids (x := 2) primeA (by decide) (by omega)
    have pair : IsCoprime (A : ℤ) 4 := by
      simpa using four.symm.pow_right (n := 2)
    simpa using pair.mul_right (coprimeOfMod aa.symm unit).of_mul_right_left
  obtain ⟨K, larger, primeK, modK⟩ := Nat.forall_exists_prime_gt_and_zmodEq
    A (by positivity) a4
  let : Fact K.Prime := ⟨primeK⟩
  have kpos := primeK.pos
  have ka : (K : ℤ) ≡ A [ZMOD 4 * (N : ℤ)] := by simpa using modK
  have same : K % 4 = A % 4 := by
    have h := ka.of_mul_right _
    unfold Int.ModEq at h
    omega
  let ε := legendreSym A c
  have cu : IsCoprime (c : ℤ) (A : ℤ) := primeAvoids primeA (by omega) (by omega)
  have sign : ε = 1 ∨ ε = -1 := chiSign cu
  obtain ⟨R, large, primeR, ra, rk⟩ :=
    auxiliary primeK primeA.pos larger sign cu (A + K + 2 * (N*K))
  let : Fact R.Prime := ⟨primeR⟩
  have clean := primeR.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (show 0 < 2 * (N*K) by positivity) (by omega))
  have kr : IsCoprime (K : ℤ) (R : ℤ) := primeAvoids primeR (by omega) (by omega)
  obtain ⟨x, target, first, second⟩ :=
    negativeResidue (A := A) (K := K) primeR primeA.pos primeK.pos (by omega)
  have bpos : (0 : ℤ) < (b : ℤ)^j := by positivity
  obtain ⟨P, Q, r, t, tp, pm, pr, qm, pq, final⟩ := bridge sieve (by positivity) base sp
    primeR.pos clean first second (-(K : ℤ)) (by omega) (by omega : (b : ℤ)^j ≠ -(K : ℤ))
    (ε * R) (fun _ hp hit mod => @upperSquare A K R _ _ ε _ _ _ ⟨hp⟩ (by omega)
      (by omega) same rfl sign ra rk kr hit (((mod.mul_left _).trans target)))
  have middle : (c : ℤ) ≡ ε * R [ZMOD (A : ℤ)] := by
    simpa only [signTwice sign] using (ra.mul_left ε).symm
  have pMod : (-(K : ℤ)) * P ≡ A [ZMOD (N : ℤ)] := by
    have h : P ≡ -1 [ZMOD (N : ℤ)*K] := by simpa using pm
    simpa using ((ka.of_mul_left _).neg.mul (h.of_mul_right _))
  have pR : -(K : ℤ) * P ≡ A [ZMOD ε * R] := by
    have h := (pr.mul_left _).trans target
    rcases sign with pos | neg
    · simpa only [pos, one_mul] using h
    · simpa only [neg, neg_one_mul, Int.modEq_neg] using h
  have nr : IsCoprime (N : ℤ) (R : ℤ) := by
    simpa using (clean.of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right N K) 2)).symm
  have cross : IsCoprime (N : ℤ) (ε * R) := (signUnit sign _).symm.mul_right nr
  have fourth := ((initial.top aa.symm).bottom middle).top (merge cross pMod pR).symm
  have qMod : Q ≡ 1 [ZMOD (N : ℤ)*K] := by simpa using qm
  have eps : ε * R ≡ 1 [ZMOD (K : ℤ)] := by
    have square : ε * ε = 1 := by rw [← sq, sq_eq_one_iff.mpr sign]
    simpa only [square] using rk.mul_left ε
  have pk : IsCoprime (-(K : ℤ)) P := by
    have h : P ≡ -1 [ZMOD (N : ℤ)*K] := by simpa using pm
    exact (coprimeOfMod (h.of_mul_left _).symm isCoprime_one_left.neg_left).symm.neg_left
  have fifth := fourth.bottom
    (merge pk (Int.modEq_neg.mpr (eps.trans (qMod.of_mul_left _).symm)) pq)
  have nq : IsCoprime (N : ℤ) Q :=
    (coprimeOfMod (qMod.of_mul_right _).symm isCoprime_one_left).symm
  refine ⟨r, t, tp, ?_⟩
  intro k compatible
  exact ⟨Q, fifth.top (merge nq (pMod.trans ((aa.of_mul_right _).trans compatible))
    (final k))⟩

end MatrixMortality.PowerSlice
