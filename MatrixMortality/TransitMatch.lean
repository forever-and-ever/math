import MatrixMortality.TransitSupply

/-!
# Splicing the four positive words

The first crossing uses a nontrivial power residue. The other three
use full turns at both ends. The final translation is nonnegative.
-/

namespace MatrixMortality.Transit.Lane

open PowerSlice
open scoped NumberTheorySymbols

variable {l : Lane} {r s : ℕ} {p w : ℤ}

theorem back (l : Lane) (r : ℕ) {u : ℕ}
    (step : (r : ℤ) ≡ l.d*u [ZMOD (l.level : ℤ)]) :
    (u : ℤ) ≡ l.d*r [ZMOD (l.level : ℤ)] := by
  have flip : l.d*(l.d*u) ≡ u [ZMOD (l.level : ℤ)] := by
    rw [← mul_assoc]
    simpa using l.involution.mul_right (u : ℤ)
  exact flip.symm.trans (step.symm.mul_left _)

private theorem fullTurn (start : l.Launch p r) (low : p ≤ 0) (pos : 0 < s)
    (tag : (s : ℤ) ≡ l.d*r [ZMOD (l.level : ℤ)]) (aim : (s : ℤ) ≡ l.f*p [ZMOD (r : ℤ)])
    (limit : ℤ) :
    ∃ z : ℤ, Hit l.n p ((l.b : ℤ)*r) z ((l.b : ℤ)*s) ∧
      l.Launch z s ∧ z ≤ limit ∧ l.f*z ≡ -(r : ℤ) [ZMOD (s : ℤ)] := by
  refine supply start pos (l.before r low s) tag aim ?_ limit
  intro k
  have periodPos := Nat.totient_pos.mpr pos
  have room := Nat.mul_pos start.stridePos periodPos
  let h := l.stride r * s.totient * k
  have cop := coprimeOfMod tag.symm (l.dUnit.mul_left start.clean)
  have unit := (cop.of_isCoprime_of_dvd_right l.adiv).symm
  have same := period unit (h := h) (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  exact ⟨h, Nat.le_mul_of_pos_left _ room, dvd_mul_of_dvd_left (dvd_mul_right ..) _,
    by simpa using (same.neg.mul_right (r : ℤ)).symm⟩

theorem matched (sieve : SquareSieve) (start : l.Launch p r) (finish : l.Launch w s)
    (pr : IsCoprime p (r : ℤ)) (ws : IsCoprime w (s : ℤ))
    (tag : (r : ℤ) ≡ s [ZMOD (l.level : ℤ)]) (same : J(l.f*p | r) = J(l.f*w | s)) :
    Hit l.n p ((l.b : ℤ)*r) w ((l.b : ℤ)*s) := by
  obtain ⟨A, B, C, large, bp, cp, al, bl, cl, ar, cb, sc, cs, power⟩ :=
    four sieve l.growth l.levelPos (dvd_mul_right ..) start.pos finish.pos start.clean
      finish.clean tag (start.fr.mul_left pr) (finish.fr.mul_left ws) same
      l.dUnit start.stridePos (l.f*p + l.d*r).toNat
  obtain ⟨u, first, au, lowU, bu⟩ :=
    supply start (by omega) (by omega) al ar power 0
  obtain ⟨v, second, bv, lowV, av⟩ :=
    fullTurn au lowU bp (bl.trans (l.back A al)) bu.symm 0
  obtain ⟨z, third, cz, lowZ, bz⟩ :=
    fullTurn bv lowV cp (cl.trans (bl.symm.mul_left _)) (cb.trans av.symm) 0
  obtain ⟨y, last, sy, lowY, cy⟩ :=
    fullTurn cz lowZ finish.pos (tag.symm.trans (l.back C cl)) (sc.trans bz.symm) w
  have align := sy.complete finish.slot (cy.trans cs)
  exact ((first.trans second).trans third).trans (last.finish finish.positive lowY align)

end MatrixMortality.Transit.Lane
