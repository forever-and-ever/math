import MatrixMortality.BinaryWindow

/-!
# Buying translations with a change of chart

The two physical letters are T(p,q) = (p+q,q) and B(p,q) = (2p,q−4p).
Put z = q+4p. Negative p/z lets us turn any residue in a doubling
orbit at odd denominator into a physical path in the original chart.
-/

namespace MatrixMortality.Binary

/-- Exact integral column action, with no rescaling and no sign change. -/
inductive Run (p q : ℤ) : ℤ → ℤ → Prop
  | nil : Run p q p q
  | T {a b : ℤ} : Run p q a b → Run p q (a+b) b
  | B {a b : ℤ} : Run p q a b → Run p q (2*a) (b-4*a)

variable {p q a b r s z : ℤ}

theorem Run.trans (h : Run p q a b) (k : Run a b r s) : Run p q r s := by
  induction k with
  | nil => exact h
  | T _ ih => exact ih.T
  | B _ ih => exact ih.B

theorem Run.scale (h : Run p q a b) (c : ℤ) :
    Run (c*p) (c*q) (c*a) (c*b) := by
  induction h with
  | nil => exact .nil
  | T _ ih => rw [mul_add]; exact ih.T
  | B _ ih => rw [mul_sub, mul_left_comm c 2, mul_left_comm c 4]; exact ih.B

theorem Run.neg (h : Run p q a b) : Run (-p) (-q) (-a) (-b) := by
  simpa only [neg_one_mul] using h.scale (-1)

theorem Run.odd (h : Run p q a b) (hq : Odd q) : Odd b := by
  induction h with
  | nil => exact hq
  | T _ ih => exact ih
  | B _ ih => exact Int.odd_iff.mpr (by have := Int.odd_iff.mp ih; omega)

theorem translate (pos : 0 < q) (le : p ≤ a) (eq : p ≡ a [ZMOD q]) :
    Run p q a q := by
  obtain ⟨m, hm⟩ := Int.modEq_iff_add_fac.mp eq
  have nonneg : 0 ≤ m := by
    by_contra neg
    have := mul_neg_of_pos_of_neg pos (show m < 0 by omega)
    omega
  have shift (n : ℕ) : Run p q (p + q*n) q := by
    induction n with
    | zero => simpa only [Nat.cast_zero, mul_zero, add_zero] using (Run.nil (p := p) (q := q))
    | succ k ih => rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]; exact ih.T
  rw [hm, ← Int.toNat_of_nonneg nonneg]
  exact shift m.toNat

private theorem double (p z : ℤ) (k : ℕ) :
    Run p (z-4*p) (2^k*p) (z-4*(2^k*p)) := by
  induction k with
  | zero => rw [pow_zero, one_mul]; exact .nil
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    convert ih.B using 1
    omega

private theorem passage (p z : ℤ) (k : ℕ) :
    Run p (z-4*p) (2^(k+2)*p-2*z) z := by
  have path := (double p z k).T.B.T.B
  rw [pow_add, mul_comm _ ((2 : ℤ)^2), mul_assoc, show (2 : ℤ)^2 = 4 by rfl]
  convert path using 1 <;> omega

/-- The direction restriction buys unbounded time for doubling,
turning a residue condition into an exact hit on integer columns. -/
theorem transfer (neg : p < 0) (pos : 0 < z) (odd : Odd z)
    (h : Orbit z p a) : Run p (z-4*p) a z := by
  obtain ⟨k, bound, residue⟩ := h.late pos odd (a.natAbs+2)
  have big : (k : ℤ) < 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k))
  have low := mul_le_mul_of_nonneg_left (show p ≤ -1 by omega)
    (show (0 : ℤ) ≤ 2^k by omega)
  have le : 2^k*p-2*z ≤ a := by rw [mul_neg_one] at low; omega
  have eq : 2^k*p-2*z ≡ a [ZMOD z] := by
    refine (Int.modEq_iff_dvd.mpr ?_).trans residue
    exact ⟨2, by ring⟩
  have walk := passage p z (k-2)
  rw [Nat.sub_add_cancel (show 2 ≤ k by omega)] at walk
  exact walk.trans (translate pos le eq)

end MatrixMortality.Binary
