import MatrixMortality.TransitRun
import MatrixMortality.TransitSieve

/-!
# From a denominator congruence to a physical word

The input slot modulo b makes the required initial translation
integral. The growing numerator term aʰ lets us bring the output
below any prescribed bound, without changing its residue.
-/

namespace MatrixMortality.Transit.Lane

open PowerSlice

variable (l : Lane)

theorem mprod : (l.m : ℤ) = l.f * l.b := by
  rw [l.mcast, f, l.prod]
  ring

theorem levelcast : (l.level : ℤ) = 4 * (l.m : ℤ) := by simp [level]

theorem mdiv : (l.m : ℤ) ∣ (l.level : ℤ) := by
  rw [l.levelcast]
  exact dvd_mul_left ..

theorem fdiv : l.f ∣ (l.level : ℤ) :=
  dvd_trans (by rw [l.mprod]; exact dvd_mul_right ..) l.mdiv

theorem bdiv : (l.b : ℤ) ∣ (l.level : ℤ) :=
  dvd_trans (by rw [l.mprod]; exact dvd_mul_left ..) l.mdiv

theorem adiv : (l.a : ℤ) ∣ (l.level : ℤ) := dvd_trans (dvd_mul_right ..) l.fdiv

theorem fb : IsCoprime l.f (l.b : ℤ) := l.apart.mul_left l.seam.symm

theorem involution : l.d*l.d ≡ 1 [ZMOD (l.level : ℤ)] := by
  refine Int.modEq_iff_add_fac.mpr ⟨-1, ?_⟩
  rw [l.levelcast, l.mcast, d]
  ring

theorem dUnit : IsCoprime l.d (l.level : ℤ) :=
  (coprimeOfMod l.involution.symm isCoprime_one_left).of_mul_left_left

theorem dSlot : l.d ≡ 1 [ZMOD (l.b : ℤ)] := by
  refine Int.modEq_iff_add_fac.mpr ⟨2*l.a, ?_⟩
  rw [d, l.prod]
  ring

theorem fSlot (p : ℤ) : l.f*p ≡ -(l.a : ℤ)*p [ZMOD (l.b : ℤ)] := by
  refine Int.modEq_iff_add_fac.mpr ⟨-(l.a : ℤ)^2*p, ?_⟩
  rw [f, l.prod]
  ring

theorem dNeg : l.d < 0 := by
  have := l.slope
  unfold d
  omega

/-- Data needed for another crossing. Coprimality of p and r is
only needed when selecting the two anchors. -/
structure Launch (p : ℤ) (r : ℕ) : Prop where
  pos : 0 < r
  clean : IsCoprime (r : ℤ) (l.level : ℤ)
  slot : (l.a : ℤ)*p ≡ r [ZMOD (l.b : ℤ)]

/-- A full turn at the input parameter and all divisors of the level. -/
def stride (r : ℕ) : ℕ := l.level.totient * r.totient

variable {l} {r s h : ℕ} {p z v x : ℤ}

theorem Launch.stridePos (ready : l.Launch p r) : 0 < l.stride r :=
  Nat.mul_pos (Nat.totient_pos.mpr l.levelPos) (Nat.totient_pos.mpr ready.pos)

theorem before (l : Lane) (r : ℕ) (low : p ≤ 0) (s : ℕ) :
    l.f * p + l.d * r ≤ s :=
  (add_nonpos (mul_nonpos_of_nonneg_of_nonpos l.fpos.le low)
    (mul_nonpos_of_nonpos_of_nonneg l.dNeg.le (Int.natCast_nonneg r))).trans (Int.natCast_nonneg s)

theorem Launch.odd (ready : l.Launch p r) : Odd r := by
  have cop : r.Coprime l.level := by simpa using ready.clean
  exact Nat.coprime_two_right.mp (cop.of_dvd_right
    (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) l.m))

theorem Launch.br (ready : l.Launch p r) : IsCoprime (l.b : ℤ) (r : ℤ) :=
  (ready.clean.of_isCoprime_of_dvd_right l.bdiv).symm

theorem Launch.fr (ready : l.Launch p r) : IsCoprime l.f (r : ℤ) :=
  (ready.clean.of_isCoprime_of_dvd_right l.fdiv).symm

theorem Launch.positive (ready : l.Launch p r) : 0 < (l.b : ℤ)*r :=
  mul_pos l.bpos (Int.natCast_pos.mpr ready.pos)

theorem Launch.complete (ready : l.Launch p r) (slot : (l.a : ℤ)*v ≡ r [ZMOD (l.b : ℤ)])
    (same : l.f*p ≡ l.f*v [ZMOD (r : ℤ)]) :
    p ≡ v [ZMOD (l.b : ℤ)*r] := by
  have left := cancelMod l.apart (ready.slot.trans slot.symm)
  have right : p ≡ v [ZMOD (r : ℤ)] := by
    have diff : (r : ℤ) ∣ l.f * (v-p) := by
      rw [mul_sub]
      exact Int.modEq_iff_dvd.mp same
    exact Int.modEq_iff_dvd.mpr (ready.fr.symm.dvd_of_dvd_mul_left diff)
  exact merge ready.br left right

private theorem powerAtLevel {k : ℤ} {u : ℕ} (unit : IsCoprime (u : ℤ) k)
    (factor : k ∣ (l.level : ℤ)) (multiple : l.level.totient ∣ h) :
    (u : ℤ)^h ≡ 1 [ZMOD k] := by
  have small : k.natAbs ∣ l.level := by simpa using Int.natAbs_dvd_natAbs.mpr factor
  have clean := unit.of_isCoprime_of_dvd_right (Int.natAbs_dvd.mpr (dvd_refl k))
  exact (period clean ((Nat.totient_dvd_of_dvd small).trans multiple)).of_dvd
    (Int.dvd_natAbs.mpr (dvd_refl _))

private theorem cost {D t y : ℤ} (dp : 0 < D) (le : x ≤ y)
    (eq : y = x + D*t) : 0 ≤ t := by
  by_contra neg
  have := mul_neg_of_pos_of_neg dp (show t < 0 by omega)
  omega

private theorem buy (ready : l.Launch p r) (long : 2 ≤ h) (time : l.stride r ∣ h)
    (room : l.f*p + l.d*r ≤ s)
    (tag : (s : ℤ) ≡ l.d*r [ZMOD (l.level : ℤ)]) (aim : (s : ℤ) ≡ l.f*p [ZMOD (r : ℤ)]) :
    ∃ z : ℤ, Hit l.n p ((l.b : ℤ)*r) z ((l.b : ℤ)*s) ∧
      l.f*z = -(l.n : ℤ)^2*s - (l.a : ℤ)^h*r := by
  have tick : l.level.totient ∣ h := (dvd_mul_right ..).trans time
  have bh := powerAtLevel l.fb.symm l.fdiv tick
  have atF : (l.b : ℤ)^h*s ≡ l.f*p + l.d*r [ZMOD l.f] := by
    simpa using bh.mul (tag.of_dvd l.fdiv)
  have atB : (l.b : ℤ)^h*s ≡ l.f*p + l.d*r [ZMOD (l.b : ℤ)] := by
    have zero := Int.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left (dvd_pow_self (l.b : ℤ) (by omega : h ≠ 0)) (s : ℤ))
    have diff : l.f*p ≡ -(r : ℤ) [ZMOD (l.b : ℤ)] :=
      (l.fSlot p).trans (by simpa using ready.slot.neg)
    exact zero.trans (by simpa using (diff.add (l.dSlot.mul_right (r : ℤ))).symm)
  have atM : (l.b : ℤ)^h*s ≡ l.f*p + l.d*r [ZMOD (l.m : ℤ)] := by
    rw [l.mprod]
    exact merge l.fb atF atB
  have ringR := period ready.br ((dvd_mul_left ..).trans time)
  have atR : (l.b : ℤ)^h*s ≡ l.f*p + l.d*r [ZMOD (r : ℤ)] := by
    simpa using (ringR.mul_right (s : ℤ)).trans (by simpa using aim :
      (1 : ℤ)*s ≡ l.f*p [ZMOD (r : ℤ)])
  have cop := (ready.clean.of_isCoprime_of_dvd_right l.mdiv).symm
  obtain ⟨t, ht⟩ := Int.modEq_iff_add_fac.mp (merge cop atM atR).symm
  have mp : 0 < (l.m : ℤ)*r := by
    rw [l.mprod, mul_assoc]
    exact mul_pos l.fpos ready.positive
  have large : (s : ℤ) ≤ (l.b : ℤ)^h*s :=
    le_mul_of_one_le_left (Int.natCast_nonneg _) (one_le_pow₀ (show (1 : ℤ) ≤ l.b by
      have := l.live
      omega))
  have paid := cost mp (room.trans large) ht
  have shift := translate (p := p) l.n ready.positive
    (le_add_of_nonneg_right (mul_nonneg ready.positive.le paid)) Int.modEq_add_fac_self.symm
  have leg : (l.b : ℤ)^h*s = l.f*(p + (l.b : ℤ)*r*t) + l.d*r := by
    rw [ht, l.mprod]
    ring
  obtain ⟨z, ⟨k, hk, cross⟩, eq⟩ := forward long leg
  exact ⟨z, ⟨k, hk, shift.trans cross⟩, eq⟩

/-- Supply a representative below any bound. The time constraint
leaves the power of a free to match the next denominator. -/
theorem supply (ready : l.Launch p r) (sp : 0 < s)
    (room : l.f*p + l.d*r ≤ s)
    (tag : (s : ℤ) ≡ l.d*r [ZMOD (l.level : ℤ)]) (aim : (s : ℤ) ≡ l.f*p [ZMOD (r : ℤ)])
    (target : ∀ t : ℕ, ∃ h : ℕ, t ≤ h ∧ l.stride r ∣ h ∧
      x ≡ -(l.a : ℤ)^h*r [ZMOD (s : ℤ)]) (limit : ℤ) :
    ∃ z : ℤ, Hit l.n p ((l.b : ℤ)*r) z ((l.b : ℤ)*s) ∧
      l.Launch z s ∧ z ≤ limit ∧ l.f*z ≡ x [ZMOD (s : ℤ)] := by
  obtain ⟨h, high, time, hit⟩ := target ((l.f*limit).natAbs + 2)
  obtain ⟨z, cross, eq⟩ := buy ready (by omega) time room tag aim
  have tick : l.level.totient ∣ h := (dvd_mul_right ..).trans time
  have ah := powerAtLevel l.apart l.bdiv tick
  have zero : -(l.n : ℤ)^2*s ≡ 0 [ZMOD (l.b : ℤ)] := by
    rw [l.prod, mul_pow]
    exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_neg.mpr
      (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _)) _)
  have slot : (l.a : ℤ)*z ≡ s [ZMOD (l.b : ℤ)] := by
    have step : l.f*z ≡ -(r : ℤ) [ZMOD (l.b : ℤ)] := by
      rw [eq]
      simpa using zero.sub (ah.mul_right (r : ℤ))
    have low : (l.a : ℤ)*z ≡ r [ZMOD (l.b : ℤ)] := by
      simpa using ((l.fSlot z).symm.trans step).neg
    exact low.trans (by simpa using ((tag.of_dvd l.bdiv).trans (l.dSlot.mul_right (r : ℤ))).symm)
  have clean := coprimeOfMod tag.symm (l.dUnit.mul_left ready.clean)
  refine ⟨z, cross, ⟨sp, clean, slot⟩, ?_, ?_⟩
  · have huge : (h : ℤ) < (l.a : ℤ)^h := by exact_mod_cast Nat.lt_pow_self l.growth
    have more : (l.a : ℤ)^h ≤ (l.a : ℤ)^h*r :=
      le_mul_of_one_le_right (by omega) (by have := ready.pos; omega)
    have neg : -(l.n : ℤ)^2*s ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (Int.natCast_nonneg _)
    exact le_of_mul_le_mul_left (by omega : l.f*z ≤ l.f*limit) l.fpos
  · rw [eq]
    refine Int.ModEq.trans ?_ hit.symm
    simpa only [zero_sub, neg_mul] using
      (Int.modEq_zero_iff_dvd.mpr (dvd_mul_left (s : ℤ) (-(l.n : ℤ)^2))).sub
        (Int.ModEq.refl ((l.a : ℤ)^h*r))

end MatrixMortality.Transit.Lane
