import MatrixMortality.CuspRun
import MatrixMortality.TransitSieve

/-!
# Buying a whole congruence class with forward words

A denominator parameter r and a mark x prescribe the top entry
modulo br. Stock at (r,x) means every representative is available,
not just those above a threshold.
-/

namespace MatrixMortality.Cusp

open PowerSlice
open Transit (Lane period)

variable (l : Lane)

/-- Denominator parameter away from the determinant. -/
structure Live (r : ℕ) : Prop where
  pos : 0 < r
  unit : IsCoprime (r : ℤ) (l.n : ℤ)

/-- All representatives at a given mark can be reached from (P,Q). -/
def Stock (P Q : ℤ) (r : ℕ) (x : ℤ) : Prop :=
  ∀ u : ℤ, (l.a : ℤ)*u ≡ -(r : ℤ) [ZMOD (l.b : ℤ)] →
    (l.a : ℤ)*u ≡ x [ZMOD (r : ℤ)] → Hit l.n P Q u ((l.b : ℤ)*r)

theorem aDiv : l.a ∣ l.n := dvd_mul_right ..
theorem bDiv : l.b ∣ l.n := dvd_mul_left ..
theorem npos : 0 < (l.n : ℤ) := by have := l.slope; omega

variable {l} {r s h : ℕ} {e P Q p w x y : ℤ}

theorem Live.left (here : Live l r) : IsCoprime (l.a : ℤ) (r : ℤ) :=
  (here.unit.of_isCoprime_of_dvd_right (by exact_mod_cast aDiv l)).symm

theorem Live.right (here : Live l r) : IsCoprime (l.b : ℤ) (r : ℤ) :=
  (here.unit.of_isCoprime_of_dvd_right (by exact_mod_cast bDiv l)).symm

theorem Live.positive (here : Live l r) : 0 < (l.b : ℤ)*r :=
  mul_pos l.bpos (Int.natCast_pos.mpr here.pos)

theorem Live.join (here : Live l r)
    (slot : (l.a : ℤ)*p ≡ (l.a : ℤ)*w [ZMOD (l.b : ℤ)])
    (mark : (l.a : ℤ)*p ≡ (l.a : ℤ)*w [ZMOD (r : ℤ)]) :
    p ≡ w [ZMOD (l.b : ℤ)*r] :=
  merge here.right (cancelMod l.apart slot) (cancelMod here.left mark)

private theorem recoil (there : Live l s) (sign : e*e = 1)
    (room : e = 1 ∨ (l.n : ℤ)*r < s) (k : ℕ) :
    -(l.n : ℤ)*weight l.n k*s - e*(l.a : ℤ)^(k+2)*r ≤ -((k : ℤ)+1) := by
  have big : (k : ℤ) < (l.n : ℤ)^(k+1) := by
    exact_mod_cast lt_trans (Nat.lt_succ_self k) (Nat.lt_pow_self l.slope)
  have bound : (l.n : ℤ)^(k+1) ≤ (l.n : ℤ)*weight l.n k := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (weight_lower (npos l) k) (npos l).le
  have mass := big.trans_le bound
  have cost : (l.a : ℤ)^(k+2) ≤ (l.n : ℤ) * ((l.n : ℤ)*weight l.n k) := by
    have le : (l.a : ℤ) ≤ l.n := by exact_mod_cast Nat.le_mul_of_pos_right l.a l.live
    refine (pow_le_pow_left₀ l.apos.le le _).trans ?_
    rw [pow_succ' _ (k+1)]
    exact mul_le_mul_of_nonneg_left bound (npos l).le
  have debt : -e*(l.a : ℤ)^(k+2)*r ≤ (l.n : ℤ)*weight l.n k*((s : ℤ)-1) := by
    rcases room with rfl | far
    · have growth := l.apos
      have unpaid : -(1 : ℤ)*(l.a : ℤ)^(k+2)*r ≤ 0 := by
        rw [neg_mul, one_mul, neg_mul]
        exact neg_nonpos.mpr (by positivity)
      exact unpaid.trans (mul_nonneg (by omega) (by have := there.pos; omega))
    · have dir : -e ≤ 1 := by
        have dirs := sq_eq_one_iff.mp (show e^2 = 1 by rw [sq, sign])
        omega
      calc
        _ ≤ 1*(l.a : ℤ)^(k+2)*r := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right dir (pow_pos l.apos _).le) (by omega)
        _ ≤ (l.n : ℤ) * ((l.n : ℤ)*weight l.n k) * r := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right cost (by omega)
        _ = (l.n : ℤ)*weight l.n k*((l.n : ℤ)*r) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by omega) (by omega)
  have paid : (k : ℤ)+1 ≤ (l.n : ℤ)*weight l.n k := by omega
  linear_combination debt + paid

private theorem cross (sign : e*e = 1) (long : 2 ≤ h)
    (row : (l.b : ℤ)^h*(e*s) = (l.a : ℤ)*p+(1-(l.n : ℤ))*r) :
    ∃ z : ℤ, Hit l.n p ((l.b : ℤ)*r) z ((l.b : ℤ)*s) ∧
      (l.a : ℤ)*z = -(l.n : ℤ)*weight l.n (h-2)*s - e*(l.a : ℤ)^h*r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' long
  let z := -(l.b : ℤ)*weight l.n k*s - e*(l.a : ℤ)^(k+1)*r
  have bottom : (l.n : ℤ)*p + (1-(l.n : ℤ))*((l.b : ℤ)*r) =
      e*(l.b : ℤ)^(k+2)*((l.b : ℤ)*s) := by
    have expr : (l.n : ℤ)*p = (l.b : ℤ)*(l.a*p) := by rw [l.prod]; ring
    rw [expr]
    linear_combination -(l.b : ℤ) * row
  have top : -weight l.n k * (e*(l.b : ℤ)^(k+2)*((l.b : ℤ)*s)) -
      (l.n : ℤ)^(k+1)*((l.b : ℤ)*r) = e*(l.b : ℤ)^(k+2)*z := by
    unfold z
    rw [l.prod, mul_pow, pow_succ (l.b : ℤ) (k+1)]
    linear_combination (l.b : ℤ)^(k+1)*l.b*(l.a : ℤ)^(k+1)*r * sign
  have en : e ≠ 0 := left_ne_zero_of_mul (sign ▸ one_ne_zero)
  refine ⟨z, ⟨1, e*(l.b : ℤ)^(k+2), one_ne_zero, mul_ne_zero en
    (pow_ne_zero _ l.bpos.ne'), ?_⟩, ?_⟩
  · simpa only [bottom, top, one_mul] using fixedRow l.n p ((l.b : ℤ)*r) k
  · unfold z
    rw [Nat.add_sub_cancel, pow_succ (l.a : ℤ) (k+1), l.prod]
    ring

/-- Once the launch equation can be paid, the negative recoil
supplies every representative at the prescribed mark. -/
theorem fill (there : Live l s) (sign : e*e = 1)
    (room : e = 1 ∨ (l.n : ℤ)*r < s)
    (tag : (e*s : ℤ) ≡ r [ZMOD (l.n : ℤ)])
    (pulses : ∀ t : ℕ, ∃ h : ℕ, t ≤ h ∧ l.n.totient ∣ h ∧
      (l.b : ℤ)^h*(e*s) ≡ x [ZMOD (r : ℤ)] ∧ y ≡ -e*(l.a : ℤ)^h*r [ZMOD (s : ℤ)])
    (pay : ∀ h : ℕ, 2 ≤ h → ∀ u : ℤ,
      (l.b : ℤ)^h*(e*s) = (l.a : ℤ)*u+(1-(l.n : ℤ))*r →
      (l.a : ℤ)*u ≡ -(r : ℤ) [ZMOD (l.b : ℤ)] →
      (l.a : ℤ)*u ≡ x [ZMOD (r : ℤ)] → Hit l.n P Q u ((l.b : ℤ)*r)) :
    Stock l P Q s y := by
  intro w slot mark
  obtain ⟨h, high, tick, aim, land⟩ := pulses (((l.a : ℤ)*w).natAbs+2)
  have long : 2 ≤ h := by omega
  have neutral := period l.apart.symm ((Nat.totient_dvd_of_dvd (aDiv l)).trans tick)
  have atA : (l.b : ℤ)^h*(e*s) ≡ (1-(l.n : ℤ))*r [ZMOD (l.a : ℤ)] := by
    have mod := Int.modEq_zero_iff_dvd.mpr (show (l.a : ℤ) ∣ l.n by exact_mod_cast aDiv l)
    refine (neutral.mul (tag.of_dvd (by exact_mod_cast aDiv l))).trans ?_
    simpa using (((Int.ModEq.refl (1 : ℤ)).sub mod).mul_right (r : ℤ)).symm
  obtain ⟨u, hu⟩ := Int.modEq_iff_add_fac.mp atA.symm
  have row : (l.b : ℤ)^h*(e*s) = (l.a : ℤ)*u+(1-(l.n : ℤ))*r := by rw [hu, add_comm]
  have atB : (l.a : ℤ)*u ≡ -(r : ℤ) [ZMOD (l.b : ℤ)] := by
    have vanish := Int.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left (dvd_pow_self (l.b : ℤ) (by omega : h ≠ 0)) (e*s : ℤ))
    have mod := Int.modEq_zero_iff_dvd.mpr (show (l.b : ℤ) ∣ l.n by exact_mod_cast bDiv l)
    have diff := vanish.sub (((Int.ModEq.refl (1 : ℤ)).sub mod).mul_right (r : ℤ))
    simpa only [row, add_sub_cancel_right, sub_zero, one_mul, zero_sub] using diff
  have atR : (l.a : ℤ)*u ≡ x [ZMOD (r : ℤ)] := by
    simpa using (show (l.a : ℤ)*u+(1-(l.n : ℤ))*r ≡ x [ZMOD (r : ℤ)] from row ▸ aim)
  obtain ⟨z, shot, eq⟩ := cross sign long row
  have small : z ≤ w := by
    have force := recoil there sign room (h-2)
    have bound := show (l.a : ℤ)*z ≤ -(((h-2 : ℕ) : ℤ)+1) by
      rw [eq]
      simpa only [Nat.sub_add_cancel long] using force
    exact le_of_mul_le_mul_left (by omega : (l.a : ℤ)*z ≤ (l.a : ℤ)*w) l.apos
  have endSlot : (l.a : ℤ)*z ≡ -(s : ℤ) [ZMOD (l.b : ℤ)] := by
    have reset := period l.apart ((Nat.totient_dvd_of_dvd (bDiv l)).trans tick)
    have back : e*(r : ℤ) ≡ s [ZMOD (l.b : ℤ)] := by
      have eqn := (tag.of_dvd (show (l.b : ℤ) ∣ l.n by exact_mod_cast bDiv l)).symm.mul_left e
      simpa only [← mul_assoc, sign, one_mul] using eqn
    rw [eq]
    have vanish := Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_neg.mpr (show (l.b : ℤ) ∣ l.n by exact_mod_cast bDiv l))
        (weight l.n (h-2))) (s : ℤ))
    have hit := ((reset.mul_left e).mul_right (r : ℤ))
    simpa using vanish.sub (hit.trans (by simpa using back :
      e*1*(r : ℤ) ≡ s [ZMOD (l.b : ℤ)]))
  have endMark : (l.a : ℤ)*z ≡ y [ZMOD (s : ℤ)] := by
    rw [eq]
    refine Int.ModEq.trans ?_ land.symm
    exact Int.modEq_iff_add_fac.mpr ⟨(l.n : ℤ)*weight l.n (h-2), by ring⟩
  have align := there.join (endSlot.trans slot.symm) (endMark.trans mark.symm)
  exact ((pay h long u row atB atR).trans shot).trans (translate _ there.positive small align)

theorem neutral (here : Live l r) (there : Live l s) (aim : (e*s : ℤ) ≡ x [ZMOD (r : ℤ)])
    (t : ℕ) :
    ∃ h : ℕ, t ≤ h ∧ l.n.totient ∣ h ∧ (l.b : ℤ)^h*(e*s) ≡ x [ZMOD (r : ℤ)] ∧
      -e*(r : ℤ) ≡ -e*(l.a : ℤ)^h*r [ZMOD (s : ℤ)] := by
  have pos := Nat.mul_pos (Nat.mul_pos (Nat.totient_pos.mpr (by have := l.slope; omega :
    0 < l.n)) (Nat.totient_pos.mpr here.pos)) (Nat.totient_pos.mpr there.pos)
  let h := l.n.totient*r.totient*s.totient*t
  have leave := period here.right (h := h) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_left ..) _) _)
  have arrive := period there.left (h := h) (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  refine ⟨h, Nat.le_mul_of_pos_left _ pos,
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _, ?_, ?_⟩
  · exact (leave.mul_right _).trans (by simpa using aim)
  · simpa using ((arrive.mul_left (-e)).mul_right (r : ℤ)).symm

theorem Stock.jump (stock : Stock l P Q r x) (here : Live l r) (there : Live l s)
    (sign : e*e = 1) (room : e = 1 ∨ (l.n : ℤ)*r < s)
    (tag : (e*s : ℤ) ≡ r [ZMOD (l.n : ℤ)]) (aim : (e*s : ℤ) ≡ x [ZMOD (r : ℤ)]) :
    Stock l P Q s (-e*r) :=
  fill there sign room tag (neutral here there aim) (fun _ _ u _ => stock u)

theorem Stock.step (stock : Stock l P Q r x) (here : Live l r) (there : Live l s)
    (tag : (s : ℤ) ≡ r [ZMOD (l.n : ℤ)]) (aim : (s : ℤ) ≡ x [ZMOD (r : ℤ)]) :
    Stock l P Q s (-(r : ℤ)) := by
  simpa using stock.jump here there (e := 1) (by decide) (.inl rfl)
    (by simpa using tag) (by simpa using aim)

theorem launch (here : Live l r) (there : Live l s)
    (slot : (l.a : ℤ)*p ≡ -(r : ℤ) [ZMOD (l.b : ℤ)])
    (room : (l.a : ℤ)*p ≤ s) (tag : (s : ℤ) ≡ r [ZMOD (l.n : ℤ)])
    (aim : (s : ℤ) ≡ (l.a : ℤ)*p [ZMOD (r : ℤ)]) :
    Stock l p ((l.b : ℤ)*r) s (-(r : ℤ)) := by
  have pulse := neutral (e := 1) here there (x := (l.a : ℤ)*p) (by simpa using aim)
  have target : -(r : ℤ) = -(1 : ℤ)*r := by ring
  rw [target]
  refine fill there (by decide) (.inl rfl) (by simpa using tag) pulse ?_
  intro h _ u row atB atR
  have grow : (s : ℤ) ≤ (l.b : ℤ)^h*(1*s) := by
    rw [one_mul]
    exact le_mul_of_one_le_left (by omega) (one_le_pow₀ l.bpos)
  have drop : (1-(l.n : ℤ))*r ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by have := l.slope; omega) (by omega)
  have enough := le_of_mul_le_mul_left (by omega : (l.a : ℤ)*p ≤ (l.a : ℤ)*u) l.apos
  exact translate _ here.positive enough (here.join (slot.trans atB.symm) atR.symm)

end MatrixMortality.Cusp
