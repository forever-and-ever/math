import MatrixMortality.BinaryTransit

/-!
# One strongly connected component of the split pair

Every pair of rational points of odd denominator communicates. We
prove exact runs to and from the vertical axis. Both inductions use
the same three linear forms in a residue and the old denominator.
-/

namespace MatrixMortality.Binary

variable {p q a b z : ℤ}

private def Cross (p q a z : ℤ) : Prop := Run p q a (z-4*a)

private theorem gate (p q : ℤ) : Cross p q (4*p-q) (9*q-28*p) := by
  have path := (Run.nil (p := p) (q := q)).B.T.T.T.T.B.T.B.T
  unfold Cross
  convert path using 1 <;> omega

private theorem gateA (t q : ℤ) : Cross (t-q) q (t-q) (4*t-3*q) := by
  unfold Cross
  rw [show 4*t-3*q-4*(t-q) = q by omega]
  exact .nil

private theorem gateB (t q : ℤ) : Cross (t-q) q (3*q-4*t) (q-12*t) := by
  have path := (Run.nil (p := t-q) (q := q)).B.T.B.T.B.T.B.T.B.T
  unfold Cross
  convert path using 1 <;> omega

private theorem returnA (t q : ℤ) : Cross (7*t-5*q) (4*t-3*q) (11*q-16*t) q := by
  have path := (Run.nil (p := 7*t-5*q) (q := 4*t-3*q)).B.T.B.T.T.T.B.T.B.T
  unfold Cross
  convert path using 1 <;> omega

private theorem returnB (t q : ℤ) : Cross (q-13*t) (q-12*t) (5*q-64*t) q := by
  have path := (Run.nil (p := q-13*t) (q := q-12*t)).B.B.T.B.T.T.B.T.B.T.T.B.T
  unfold Cross
  convert path using 1 <;> omega

private theorem returnC (t q : ℤ) : Cross (8*q-25*t) (9*q-28*t) (41*q-128*t) q := by
  have path := (Run.nil (p := 8*q-25*t) (q := 9*q-28*t)).B.T.T.B.T.B.B.T.B.T.B.B.T
  unfold Cross
  convert path using 1 <;> omega

private def Falls (p q : ℤ) : Prop := ∃ d, Run p q 0 d

private theorem Falls.pre (h : Falls a b) (path : Run p q a b) : Falls p q := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d, path.trans hd⟩

private theorem Falls.neg (h : Falls p q) : Falls (-p) (-q) := by
  obtain ⟨d, hd⟩ := h
  exact ⟨-d, by simpa only [neg_zero] using hd.neg⟩

private theorem descend (n : ℕ) (neg : p < 0) (pos : 0 < z) (odd : Odd z)
    (size : z.toNat = n) : Falls p (z-4*p) := by
  induction n using Nat.strong_induction_on generalizing p z with
  | h n ih =>
    by_cases divides : z ∣ p
    · have orbit : Orbit z p 0 :=
        ⟨0, by simpa only [pow_zero, one_mul] using Int.modEq_zero_iff_dvd.mpr divides⟩
      exact ⟨z, transfer neg pos odd orbit⟩
    have step {x u v : ℤ} (h : Orbit z p x) (word : Cross x z u v)
        (opposite : u < 0 ∧ 0 < v ∨ 0 < u ∧ v < 0)
        (small : v.natAbs < n) : Falls p (z-4*p) := by
      have path := (transfer neg pos odd h).trans word
      have par := Int.odd_iff.mp (path.odd (Int.odd_iff.mpr (by
        have := Int.odd_iff.mp odd
        omega)))
      refine Falls.pre ?_ path
      rcases opposite with left | right
      · exact ih v.toNat (by omega) left.1 left.2 (Int.odd_iff.mpr (by omega)) rfl
      · have next := ih (-v).toNat (by omega) (p := -u) (z := -v)
          (by omega) (by omega) (Int.odd_iff.mpr (by omega)) rfl
        convert next.neg using 1 <;> omega
    obtain ⟨t, orbit, win⟩ := window pos odd divides
    have prev : Orbit z p (t-z) := orbit.change (Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩)
    rcases win with first | second | third
    · exact step prev (gateA t z) (.inl ⟨by omega, by omega⟩) (by omega)
    · exact step prev (gateB t z) (.inr ⟨by omega, by omega⟩) (by omega)
    · exact step orbit (gate t z) (.inr ⟨by omega, by omega⟩) (by omega)

private theorem enter (p : ℤ) (pos : 0 < q) (odd : Odd q) : Falls p q := by
  let a := p + q*(p.natAbs + 1 : ℤ)
  have big : q ≤ a := by
    have bound := mul_le_mul_of_nonneg_right (show 1 ≤ q by omega)
      (show 0 ≤ (p.natAbs : ℤ) by omega)
    dsimp only [a]
    rw [mul_add, mul_one]
    omega
  have path := (translate pos (show p ≤ a by
    dsimp only [a]
    exact le_add_of_nonneg_right (mul_nonneg pos.le (by omega)))
    (Int.modEq_iff_add_fac.mpr ⟨_, rfl⟩)).trans (gate a q)
  have par := Int.odd_iff.mp odd
  have next := descend _ (p := -(4*a-q)) (z := -(9*q-28*a)) (by omega) (by omega)
    (Int.odd_iff.mpr (by omega)) rfl
  refine Falls.pre ?_ path
  convert next.neg using 1 <;> omega

theorem to_zero (p : ℤ) (odd : Odd q) : ∃ d, Odd d ∧ Run p q 0 d := by
  have par := Int.odd_iff.mp odd
  have fall : Falls p q := by
    by_cases pos : 0 < q
    · exact enter p pos odd
    · have path := enter (-p) (q := -q) (by omega) (Int.odd_iff.mpr (by omega))
      simpa only [neg_neg] using path.neg
  obtain ⟨d, hd⟩ := fall
  exact ⟨d, hd.odd odd, hd⟩

private def Rises (p q : ℤ) : Prop := ∃ d, Odd d ∧ Run 0 d p q

private theorem Rises.neg (h : Rises p q) : Rises (-p) (-q) := by
  obtain ⟨d, odd, hd⟩ := h
  exact ⟨-d, odd.neg, by simpa only [neg_zero] using hd.neg⟩

private theorem integral (pos : 0 < q) (odd : Odd q) (divides : q ∣ p) :
    Rises p q := by
  have path : Cross 0 q (-q) q := by
    have run := (Run.nil (p := 0) (q := q)).T.T.B.T.B.T
    unfold Cross
    convert run using 1 <;> omega
  have orbit : Orbit q (-q) p := by
    refine ⟨0, Int.modEq_iff_dvd.mpr ?_⟩
    rw [pow_zero, one_mul, sub_neg_eq_add]
    exact dvd_add divides (dvd_refl q)
  exact ⟨q, odd, Run.trans path (transfer (by omega) pos odd orbit)⟩

private theorem ascend (n : ℕ) (p : ℤ) (pos : 0 < q) (odd : Odd q)
    (size : q.toNat = n) : Rises p q := by
  induction n using Nat.strong_induction_on generalizing p q with
  | h n ih =>
    by_cases divides : q ∣ p
    · exact integral pos odd divides
    obtain ⟨t, orbit, win⟩ := window pos odd (x := -p) (by simpa only [dvd_neg] using divides)
    have back : Orbit q p (-t) := by simpa only [neg_neg] using orbit.neg
    have par := Int.odd_iff.mp odd
    have step {u v w : ℤ} (word : Cross u v w q) (neg : w < 0) (d : ℕ)
        (eq : 2^d*(-t) ≡ w [ZMOD q]) (hv : Odd v) (small : v.natAbs < n) :
        Rises p q := by
      have prev : Rises u v := by
        have nz := Int.odd_iff.mp hv
        by_cases pos' : 0 < v
        · exact ih v.toNat (by omega) u pos' hv rfl
        · have up := ih (-v).toNat (by omega) (-u) (q := -v) (by omega) hv.neg rfl
          simpa only [neg_neg] using up.neg
      obtain ⟨s, hs, path⟩ := prev
      have last := transfer neg pos odd (((back.times d).change eq).reverse pos odd)
      exact ⟨s, hs, (path.trans word).trans last⟩
    rcases win with first | second | third
    · exact step (returnA t q) (by omega) 4 (Int.modEq_iff_dvd.mpr ⟨11, by ring⟩)
        (Int.odd_iff.mpr (by omega)) (by omega)
    · exact step (returnB t q) (by omega) 6 (Int.modEq_iff_dvd.mpr ⟨5, by ring⟩)
        (Int.odd_iff.mpr (by omega)) (by omega)
    · exact step (returnC t q) (by omega) 7 (Int.modEq_iff_dvd.mpr ⟨41, by ring⟩)
        (Int.odd_iff.mpr (by omega)) (by omega)

theorem from_zero (p : ℤ) (odd : Odd q) : ∃ d, Odd d ∧ Run 0 d p q := by
  change Rises p q
  by_cases pos : 0 < q
  · exact ascend _ p pos odd rfl
  · have par := Int.odd_iff.mp odd
    have path := ascend _ (-p) (q := -q) (by omega) odd.neg rfl
    simpa only [neg_neg] using path.neg

/-- Every pair of lines represented with odd denominators communicates.
The two odd factors are nonzero, and the run uses only forward letters. -/
theorem connected (p a : ℤ) (hq : Odd q) (hb : Odd b) :
    ∃ c d, Odd c ∧ Odd d ∧ Run (c*p) (c*q) (d*a) (d*b) := by
  obtain ⟨d, hd, down⟩ := to_zero p hq
  obtain ⟨c, hc, up⟩ := from_zero a hb
  refine ⟨c, d, hc, hd, (down.scale c).trans ?_⟩
  simpa only [mul_zero, mul_comm d c] using up.scale d

end MatrixMortality.Binary
