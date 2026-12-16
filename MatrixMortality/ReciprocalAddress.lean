import MatrixMortality.ReciprocalLayout

/-!
# What the input point specifies

The first gap of the four-tap polynomial is recovered from the exact
two-adic order of the first factor minus one.
-/

namespace MatrixMortality.Reciprocal

theorem trial_unique {j k t v : ℕ} (eq : trial j t = trial k v) : j = k := by
  have exactOrder (i r : ℕ) : trial i r = 1 + 2^i*(1+2*r) := by
    rw [trial, pow_succ]
    ring
  have same : 2^j*(1+2*t) = 2^k*(1+2*v) := by
    rw [exactOrder, exactOrder] at eq
    exact Nat.add_left_cancel eq
  have unit (i r : ℕ) : (2^i).Coprime (1+2*r) := by
    refine Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr ?_)
    rw [Nat.odd_iff]
    omega
  refine Nat.le_antisymm ?_ ?_
  · have h : 2^j ∣ 2^k*(1+2*v) := same ▸ dvd_mul_right _ _
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
      ((unit j v).dvd_of_dvd_mul_right h)
  · have h : 2^k ∣ 2^j*(1+2*t) := same.symm ▸ dvd_mul_right _ _
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
      ((unit k t).dvd_of_dvd_mul_right h)

namespace Layout

variable (b : Layout)

theorem address (s : Mask) {F : ℤ} (pos : 0 < F) :
    ∃ t : ℕ, (trial (b.e*s.a) t : ℤ) = s.value b.B + b.B^s.m * F := by
  let X := s.value b.B + b.B^s.m * F
  have unit := b.base
  have high := pow_le_pow_right₀ unit.le s.um.le
  have price := le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans unit.le) s.m)
    (show 1 ≤ F by omega)
  have gain : 2 * b.B^s.a ≤ b.B^s.n := by
    calc
      _ ≤ b.B*b.B^s.a := mul_le_mul_of_nonneg_right (by omega)
        (pow_nonneg (by omega) _)
      _ = b.B^(s.a+1) := (pow_succ' _ _).symm
      _ ≤ b.B^s.n := pow_le_pow_right₀ unit.le s.an
  have main : (2:ℤ)^(b.e*s.a) = b.B^s.a := pow_mul _ _ _
  have lower : 1 + (2:ℤ)^(b.e*s.a) ≤ X := by
    unfold X Mask.value
    omega
  have multiple (j : ℕ) (gt : s.a < j) : (2:ℤ)^(b.e*s.a+1) ∣ b.B^j := by
    rw [B, ← pow_mul]
    exact pow_dvd_pow _ (Nat.mul_lt_mul_of_pos_left gt b.bits)
  have div : (2:ℤ)^(b.e*s.a+1) ∣ X - (1 + (2:ℤ)^(b.e*s.a)) := by
    have dn := multiple s.n s.an
    have du := multiple s.u (s.an.trans s.nu)
    have dm := multiple s.m (s.an.trans (s.nu.trans s.um))
    have e : (2:ℤ)^(b.e*s.a+1) ∣ 2*b.B^s.a := by rw [pow_succ', main]
    unfold X Mask.value
    rw [main, show 1-b.B^s.a+b.B^s.n-b.B^s.u+b.B^s.m*F-(1+b.B^s.a) =
      (b.B^s.n-b.B^s.u+b.B^s.m*F)-2*b.B^s.a by ring]
    exact dvd_sub (dvd_add (dvd_sub dn du) (dvd_mul_of_dvd_left dm F)) e
  obtain ⟨t, eq⟩ := div
  have good : 0 ≤ t := nonneg_of_mul_nonneg_right
    (eq ▸ sub_nonneg.mpr lower) (by positivity : (0:ℤ) < 2^(b.e*s.a+1))
  refine ⟨t.toNat, ?_⟩
  unfold trial
  push_cast
  rw [Int.toNat_of_nonneg good, mul_comm t, ← eq]
  change _ = X
  ring

end Layout

end MatrixMortality.Reciprocal
