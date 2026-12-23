import MatrixMortality.CuspStock

/-!
# Crossing between two marks

The first of the four crossings spends its power to adjust the next
mark. Two negative orientations change the Jacobi sign while restoring
the residue of the parameter. Neither operation uses an inverse.
-/

namespace MatrixMortality.Cusp

open PowerSlice
open Transit (Lane period four symbol minus opposite swapOpposite signSquare)
open scoped NumberTheorySymbols

/-- Include the modulus of the reciprocity sign. -/
def wheel (l : Lane) : ℕ := 4*l.n

/-- Odd, positive parameter prime to the determinant. -/
structure Clean (l : Lane) (r : ℕ) : Prop where
  pos : 0 < r
  unit : IsCoprime (r : ℤ) (wheel l : ℤ)

theorem wheelPos (l : Lane) : 0 < wheel l :=
  Nat.mul_pos (by decide) (lt_trans Nat.one_pos l.slope)

theorem fourDiv (l : Lane) : (4 : ℤ) ∣ (wheel l : ℤ) := by
  simp [wheel]

theorem detDiv (l : Lane) : (l.n : ℤ) ∣ (wheel l : ℤ) := by
  simp [wheel]

variable {l : Lane} {r s i : ℕ} {e P Q x y : ℤ}

theorem Clean.live (here : Clean l r) : Live l r :=
  ⟨here.pos, here.unit.of_isCoprime_of_dvd_right (detDiv l)⟩

theorem Clean.odd (here : Clean l r) : Odd r := by
  have cop : r.Coprime (wheel l) := by simpa using here.unit
  exact Nat.coprime_two_right.mp (cop.of_dvd_right (dvd_mul_of_dvd_left
    (by decide : 2 ∣ 4) l.n))

private theorem matchSign (sieve : SquareSieve) (stock : Stock l P Q r x)
    (here : Clean l r) (there : Clean l s)
    (tag : (r : ℤ) ≡ s [ZMOD (wheel l : ℤ)])
    (xr : IsCoprime x (r : ℤ)) (ys : IsCoprime y (s : ℤ)) (same : J(x | r) = J(y | s)) :
    Stock l P Q s y := by
  have step := Nat.mul_pos (Nat.totient_pos.mpr (lt_trans Nat.one_pos l.slope))
    (Nat.totient_pos.mpr here.pos)
  obtain ⟨A, B, C, ap, bp, cp, al, bl, cl, ar, cb, sc, cs, power⟩ :=
    four sieve l.growth (wheelPos l) (dvd_mul_right ..) here.pos there.pos here.unit
      there.unit tag xr ys same isCoprime_one_left step 0
  have al' : (A : ℤ) ≡ r [ZMOD (wheel l : ℤ)] := by simpa using al
  have cl' : (C : ℤ) ≡ r [ZMOD (wheel l : ℤ)] := by simpa using cl
  have liveA : Live l A := ⟨ap, coprimeOfMod (al'.of_dvd (detDiv l)).symm here.live.unit⟩
  have liveB : Live l B := ⟨bp, coprimeOfMod (bl.of_dvd (detDiv l)).symm here.live.unit⟩
  have liveC : Live l C := ⟨cp, coprimeOfMod (cl'.of_dvd (detDiv l)).symm here.live.unit⟩
  have first : Stock l P Q A (B : ℤ) := by
    refine fill (e := 1) (x := x) liveA (by decide) (.inl rfl)
      (by simpa using al'.of_dvd (detDiv l)) ?_ (fun _ _ u _ => stock u)
    intro t
    obtain ⟨h, high, tick, aim⟩ := power t
    have bh := period here.live.right ((dvd_mul_left ..).trans tick)
    refine ⟨h, high, (dvd_mul_right ..).trans tick, ?_, ?_⟩
    · simpa using (bh.mul_right (A : ℤ)).trans (by simpa using ar : (1 : ℤ)*A ≡ x [ZMOD (r : ℤ)])
    · simpa using aim
  have second := first.step liveA liveB ((bl.trans al'.symm).of_dvd (detDiv l))
    (Int.ModEq.refl _)
  have third := second.step liveB liveC ((cl'.trans bl.symm).of_dvd (detDiv l)) cb
  have last := third.step liveC there.live ((tag.symm.trans cl'.symm).of_dvd (detDiv l)) sc
  exact fun u slot mark => last u slot (mark.trans cs.symm)

/-- Choose the exact tag at the next parameter, subject to the signed
determinant condition. -/
theorem Stock.route (stock : Stock l P Q r x) (here : Clean l r)
    (xr : IsCoprime x (r : ℤ)) (sign : e*e = 1)
    (dest : IsCoprime y (wheel l : ℤ)) (tag : e*y ≡ r [ZMOD (l.n : ℤ)]) :
    ∃ s : ℕ, Clean l s ∧ (s : ℤ) ≡ y [ZMOD (wheel l : ℤ)] ∧
      (e*s : ℤ) ≡ x [ZMOD (r : ℤ)] ∧ Stock l P Q s (-e*r) ∧ IsCoprime (-e*r) (s : ℤ) := by
  have unit (m : ℤ) : IsCoprime e m := ⟨e, 0, by simpa using sign⟩
  obtain ⟨s, high, prime, sl, sr⟩ := splitPrime (wheelPos l) here.pos here.unit.symm dest
    ((unit _).mul_left xr) (l.n*r)
  have clean : Clean l s := ⟨prime.pos, coprimeOfMod sl.symm dest⟩
  have room : (l.n : ℤ)*r < s := by exact_mod_cast high
  have aim : (e*s : ℤ) ≡ x [ZMOD (r : ℤ)] := by
    simpa only [← mul_assoc, sign, one_mul] using sr.mul_left e
  have adjust := ((sl.of_dvd (detDiv l)).mul_left e).trans tag
  have fresh := (coprimeOfMod aim.symm xr).of_mul_left_right.symm
  exact ⟨s, clean, sl, aim, stock.jump here.live clean.live sign (.inr room) adjust aim,
    (unit _).neg_left.mul_left fresh⟩

private theorem reverse (stock : Stock l P Q r x) (here : Clean l r)
    (xr : IsCoprime x (r : ℤ)) :
    ∃ s : ℕ, Clean l s ∧ (s : ℤ) ≡ -(r : ℤ) [ZMOD (wheel l : ℤ)] ∧
      Stock l P Q s (r : ℤ) ∧ IsCoprime (r : ℤ) (s : ℤ) ∧
      J(r | s) = J(-1 | r)*J(x | r) := by
  obtain ⟨s, clean, sl, sr, next, rs⟩ := stock.route here xr (e := -1) (by decide)
    here.unit.neg_left (by simp)
  have aim : -(s : ℤ) ≡ x [ZMOD (r : ℤ)] := by simpa using sr
  refine ⟨s, clean, sl, by simpa using next, by simpa using rs, ?_⟩
  rw [swapOpposite here.odd (sl.of_dvd (fourDiv l)), ← symbol aim, minus s,
    ← mul_assoc, ← sq, signSquare (isCoprime_one_left.neg_left), one_mul]

/-- After at most two reversals the four-crossing bridge has the
correct sign. Only the tag modulo the wheel has to agree. -/
theorem Stock.bridge (sieve : SquareSieve) (stock : Stock l P Q r x)
    (here : Clean l r) (there : Clean l s)
    (tag : (r : ℤ) ≡ s [ZMOD (wheel l : ℤ)])
    (xr : IsCoprime x (r : ℤ)) (ys : IsCoprime y (s : ℤ)) :
    Stock l P Q s y := by
  have squares := (signSquare xr).trans (signSquare ys).symm
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ squares with same | flip
  · exact matchSign sieve stock here there tag xr ys same
  · obtain ⟨i, middle, ir, step, ri, left⟩ := reverse stock here xr
    obtain ⟨j, last, ji, done, ij, right⟩ := reverse step middle ri
    have back : (j : ℤ) ≡ r [ZMOD (wheel l : ℤ)] := by simpa using ji.trans ir.neg
    have equal : J(i | j) = J(y | s) := by
      rw [right, left, ← mul_assoc, mul_comm J(-1 | i),
        opposite here.odd (ir.of_dvd (fourDiv l)), flip, neg_one_mul, neg_neg]
    exact matchSign sieve done last there (back.trans tag) ij ys equal

end MatrixMortality.Cusp
