import MatrixMortality.TransitMatch

/-!
# Reversing the quadratic sign with two directed words
-/

namespace MatrixMortality.Transit.Lane

open PowerSlice
open scoped NumberTheorySymbols

variable {l : Lane} {p w : ℤ} {r s h : ℕ}

/-- The stationary profile before removing primes of n−1. -/
structure Station (l : Lane) (p : ℤ) (r : ℕ) : Prop where
  pos : 0 < r
  free : IsCoprime (r : ℤ) (l.n : ℤ)
  slot : (l.a : ℤ)*p ≡ r [ZMOD (l.b : ℤ)]
  primitive : IsCoprime p (r : ℤ)

theorem ndiv (l : Lane) : (l.n : ℤ) ∣ (l.level : ℤ) :=
  dvd_trans (by rw [l.mcast]; exact dvd_mul_right ..) l.mdiv

theorem Station.unit (here : l.Station p r) : IsCoprime ((l.a : ℤ)*p) (r : ℤ) := by
  have apart : IsCoprime (r : ℤ) ((l.a : ℤ)*l.b) := l.prod ▸ here.free
  exact apart.of_mul_right_left.symm.mul_left here.primitive

theorem Launch.station (here : l.Launch p r) (prim : IsCoprime p (r : ℤ)) :
    l.Station p r :=
  ⟨here.pos, here.clean.of_isCoprime_of_dvd_right l.ndiv, here.slot, prim⟩

theorem reverseLeg (here : l.Station p r) (pos : 0 < s)
    (clean : IsCoprime (s : ℤ) (l.level : ℤ)) (long : 1 ≤ h)
    (room : (l.a : ℤ)*p + ((l.n : ℤ)-1)*r ≤ s)
    (atA : (l.b : ℤ)^h*s ≡ -(r : ℤ) [ZMOD (l.a : ℤ)])
    (atB : (s : ℤ) ≡ -(l.a : ℤ)^h*r [ZMOD (l.b : ℤ)])
    (atR : (l.b : ℤ)^h*s ≡ (l.a : ℤ)*p [ZMOD (r : ℤ)]) :
    ∃ z : ℤ, Hit l.n p ((l.b : ℤ)*r) z ((l.b : ℤ)*s) ∧ l.Launch z s ∧
      IsCoprime z (s : ℤ) ∧ (l.a : ℤ)*z ≡ -(l.a : ℤ)^h*r [ZMOD (s : ℤ)] := by
  let c := (l.a : ℤ)*p + ((l.n : ℤ)-1)*r
  have ca : c ≡ -(r : ℤ) [ZMOD (l.a : ℤ)] := by
    refine Int.modEq_iff_add_fac.mpr ⟨-p-(l.b : ℤ)*r, ?_⟩
    unfold c
    rw [l.prod]
    ring
  have cb : c ≡ 0 [ZMOD (l.b : ℤ)] := by
    have add : c ≡ (l.a : ℤ)*p-r [ZMOD (l.b : ℤ)] := by
      refine Int.modEq_iff_add_fac.mpr ⟨-(l.a : ℤ)*r, ?_⟩
      unfold c
      rw [l.prod]
      ring
    exact add.trans (by simpa using here.slot.sub (Int.ModEq.refl (r : ℤ)))
  have bzero := Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left
    (dvd_pow_self (l.b : ℤ) (by omega : h ≠ 0)) (s : ℤ))
  have cn : c ≡ (l.b : ℤ)^h*s [ZMOD (l.n : ℤ)] := by
    rw [l.prod]
    exact merge l.apart (ca.trans atA.symm) (cb.trans bzero.symm)
  have cr : c ≡ (l.b : ℤ)^h*s [ZMOD (r : ℤ)] := by
    simpa [c] using atR.symm
  obtain ⟨t, ht⟩ := Int.modEq_iff_add_fac.mp (merge here.free.symm cn cr)
  have high : (s : ℤ) ≤ (l.b : ℤ)^h*s :=
    le_mul_of_one_le_left (Int.natCast_nonneg _) (one_le_pow₀ (show (1 : ℤ) ≤ l.b by
      have := l.live
      omega))
  have paid : 0 ≤ t := by
    have cp : c ≤ (l.b : ℤ)^h*s := room.trans high
    have dp := mul_pos (show (0 : ℤ) < l.n by have := l.slope; omega)
      (Int.natCast_pos.mpr here.pos)
    by_contra neg
    have := mul_neg_of_pos_of_neg dp (show t < 0 by omega)
    omega
  have live := mul_pos l.bpos (Int.natCast_pos.mpr here.pos)
  have shift := translate (p := p) l.n live
    (le_add_of_nonneg_right (mul_nonneg live.le paid)) Int.modEq_add_fac_self.symm
  have leg : (l.b : ℤ)^h*s = (l.a : ℤ)*(p+(l.b : ℤ)*r*t) + ((l.n : ℤ)-1)*r := by
    rw [ht]
    unfold c
    rw [l.prod]
    ring
  obtain ⟨z, ⟨k, hk, word⟩, eq⟩ := reverse long leg
  have mod (M : ℕ) (unit : IsCoprime ((l.n : ℤ)-1) (M : ℤ))
      (div : (M : ℤ) ∣ (l.b : ℤ)*s) :
      (l.a : ℤ)*z ≡ -(l.a : ℤ)^h*r [ZMOD (M : ℤ)] := by
    refine cancelMod unit (Int.modEq_iff_dvd.mpr ?_)
    have off : (M : ℤ) ∣ ((l.n : ℤ)-1) * (l.a*z + (l.a : ℤ)^h*r) := by
      rw [eq]
      exact dvd_mul_of_dvd_left div _
    rw [← mul_sub, show -(l.a : ℤ)^h*r-l.a*z = -(l.a*z+(l.a : ℤ)^h*r) by ring, mul_neg]
    exact dvd_neg.mpr off
  have slot := (mod l.b l.seam.symm (dvd_mul_right ..)).trans atB.symm
  have red := mod s (clean.of_isCoprime_of_dvd_right l.fdiv).symm.of_mul_left_right
    (dvd_mul_left ..)
  have separate : IsCoprime (s : ℤ) (r : ℤ) :=
    (coprimeOfMod atR.symm here.unit).of_mul_left_right
  have cop := (clean.of_isCoprime_of_dvd_right l.adiv).symm
  have unit := coprimeOfMod red.symm (cop.pow_left.neg_left.mul_left separate.symm)
  exact ⟨z, ⟨k, hk, shift.trans word⟩, ⟨pos, clean, slot⟩, unit.of_mul_left_right, red⟩

private theorem jump (start : l.Launch p r) (prim : IsCoprime p (r : ℤ)) :
    ∃ (z : ℤ) (s : ℕ), Hit l.n p ((l.b : ℤ)*r) z ((l.b : ℤ)*s) ∧
      l.Launch z s ∧ IsCoprime z (s : ℤ) ∧ (s : ℤ) ≡ -(r : ℤ) [ZMOD (l.level : ℤ)] ∧
      J((l.a : ℤ)*z | s) = J(-1 | s)*J((l.a : ℤ)*p | r) := by
  have here := start.station prim
  obtain ⟨s, large, prime, sl, sr⟩ := splitPrime l.levelPos here.pos start.clean.symm
    start.clean.neg_left here.unit ((l.a : ℤ)*p + ((l.n : ℤ)-1)*r).toNat
  have clean := coprimeOfMod sl.symm start.clean.neg_left
  let h := l.stride r * s.totient
  have long : 1 ≤ h := Nat.mul_pos start.stridePos (Nat.totient_pos.mpr prime.pos)
  have tick : l.level.totient ∣ h := dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have bh := period l.apart.symm ((Nat.totient_dvd_of_dvd
    (show l.a ∣ l.level by exact_mod_cast l.adiv)).trans tick)
  have ah := period l.apart ((Nat.totient_dvd_of_dvd
    (show l.b ∣ l.level by exact_mod_cast l.bdiv)).trans tick)
  have turn := period start.br (h := h) (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  obtain ⟨z, word, endPt, zs, new⟩ := reverseLeg here prime.pos clean long (by omega)
    (by simpa using bh.mul (sl.of_dvd l.adiv))
    (by simpa using (sl.of_dvd l.bdiv).trans (by simpa using (ah.neg.mul_right (r : ℤ)).symm :
      -(r : ℤ) ≡ -(l.a : ℤ)^h*r [ZMOD (l.b : ℤ)]))
    (by simpa using turn.mul sr)
  have done := period (clean.of_isCoprime_of_dvd_right l.adiv).symm (h := h) (dvd_mul_left ..)
  have neg : (l.a : ℤ)*z ≡ -(r : ℤ) [ZMOD (s : ℤ)] :=
    new.trans (by simpa using done.neg.mul_right (r : ℤ))
  have four := sl.of_dvd (show (4 : ℤ) ∣ l.level by rw [l.levelcast]; exact dvd_mul_right ..)
  refine ⟨z, s, word, endPt, zs, sl, ?_⟩
  rw [symbol neg, minus r, swapOpposite start.odd four, symbol sr]

private theorem switch (start : l.Launch p r) (prim : IsCoprime p (r : ℤ)) :
    ∃ (z : ℤ) (s : ℕ), Hit l.n p ((l.b : ℤ)*r) z ((l.b : ℤ)*s) ∧
      l.Launch z s ∧ IsCoprime z (s : ℤ) ∧ (s : ℤ) ≡ r [ZMOD (l.level : ℤ)] ∧
      J(l.f*z | s) = -J(l.f*p | r) := by
  obtain ⟨u, i, first, middle, ui, ir, startSign⟩ := jump start prim
  obtain ⟨z, s, second, last, zs, si, endSign⟩ := jump middle ui
  have sr : (s : ℤ) ≡ r [ZMOD (l.level : ℤ)] := by simpa using si.trans ir.neg
  have tag : (s : ℤ) ≡ r [ZMOD 4 * ((l.n : ℤ)-1).natAbs] := by
    have pos : (0 : ℤ) ≤ l.n-1 := by have := l.slope; omega
    refine sr.of_dvd ?_
    rw [l.levelcast, l.mcast, Int.natCast_natAbs, abs_of_nonneg pos]
    exact mul_dvd_mul_left _ (dvd_mul_left ..)
  have eq : s % (4*((l.n : ℤ)-1).natAbs) = r % (4*((l.n : ℤ)-1).natAbs) :=
    Int.natCast_modEq_iff.mp (by simpa using tag)
  have common : J((l.n : ℤ)-1 | s) = J((l.n : ℤ)-1 | r) := by
    rw [jacobiSym.mod_right _ last.odd, jacobiSym.mod_right _ start.odd, eq]
  have four := si.of_dvd (show (4 : ℤ) ∣ l.level by rw [l.levelcast]; exact dvd_mul_right ..)
  have flip : J((l.a : ℤ)*z | s) = -J((l.a : ℤ)*p | r) := by
    rw [endSign, startSign, ← mul_assoc, mul_comm J(-1 | s), opposite middle.odd four, neg_one_mul]
  refine ⟨z, s, first.trans second, last, zs, sr, ?_⟩
  rw [f, mul_right_comm _ _ z, mul_right_comm _ _ p, jacobiSym.mul_left,
    jacobiSym.mul_left ((l.a : ℤ)*p), common, flip, neg_mul]

/-- All clean points of one denominator class communicate, without
a test on their quadratic signs. -/
theorem connect (sieve : SquareSieve) (start : l.Launch p r) (finish : l.Launch w s)
    (pr : IsCoprime p (r : ℤ)) (ws : IsCoprime w (s : ℤ))
    (tag : (r : ℤ) ≡ s [ZMOD (l.level : ℤ)]) :
    Hit l.n p ((l.b : ℤ)*r) w ((l.b : ℤ)*s) := by
  have left := signSquare (start.fr.mul_left pr)
  have right := signSquare (finish.fr.mul_left ws)
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (left.trans right.symm) with same | opposite
  · exact matched sieve start finish pr ws tag same
  · obtain ⟨z, u, word, next, zu, ur, flip⟩ := switch start pr
    have adjusted := flip.trans (by rw [opposite, neg_neg] : -J(l.f*p | r) = J(l.f*w | s))
    exact word.trans (matched sieve next finish zu ws (ur.trans tag) adjusted)

end MatrixMortality.Transit.Lane
