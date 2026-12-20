import MatrixMortality.ClockLoss

/-!
# The gap product at a pair of reciprocal transfers

At a good prime the cost of an inversion is the square of the local
height of its value at infinity. In two consecutive comparisons closing
on the same gap size, the product of the gaps can neither shrink below
one nor exceed the higher of the two costs.
-/

namespace MatrixMortality.ClockToll

open ClockLoss

section Local

variable {K R : Type*} [Field K] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {N : AbsoluteValue K R} (ultra : IsNonarchimedean N)

include ultra

/-- Write a nonaffine bridge as z + r/(w-t). The two columns give the
height of z, the bound on the pole t and the size of r. -/
theorem pulse {a b c d z r t : K} (w : Bridge N a b c d)
    (out : z*c = a) (door : t*c = -d) (cost : r*c^2 = b*c-a*d) :
    N t ≤ max (N z) 1 ∧ N r = (max (N z) 1)^2 := by
  have peak : max (N z) 1 * N c = 1 := by
    rw [max_mul_of_nonneg _ _ (N.nonneg _), ← N.map_mul, out, one_mul]
    simpa using w.width ultra 1 0
  have hc : 0 < N c := (N.nonneg _).lt_of_ne fun e => by
    rw [← e, mul_zero] at peak
    exact zero_ne_one peak
  constructor
  · exact le_of_mul_le_mul_right (by rw [peak, ← N.map_mul, door, N.map_neg]; exact w.corner) hc
  · refine mul_right_cancel₀ (pow_ne_zero 2 hc.ne') ?_
    rw [← mul_pow, peak, one_pow, ← N.map_pow, ← N.map_mul, cost, N.map_sub, w.unit]

/-- The product differs from the previous inversion cost, up to a
unit, by the old gap times the difference between the bias and pole. -/
theorem compare {x y s b t : K} {h : R}
    (gap : x*y = s + (b-t)*y) (bias : N b ≤ h) (pole : N t ≤ h) :
    N (x*y) ≤ max (N s) (h*N y) ∧ N s ≤ max (N (x*y)) (h*N y) := by
  have small : N ((b-t)*y) ≤ h*N y := by
    rw [N.map_mul, sub_eq_add_neg]
    exact mul_le_mul_of_nonneg_right ((ultra _ _).trans
      (max_le bias (by rwa [N.map_neg]))) (N.nonneg _)
  constructor
  · rw [gap]
    exact (ultra _ _).trans (max_le_max le_rfl small)
  · have eq : s = x*y + -((b-t)*y) := by rw [gap, add_neg_cancel_right]
    calc
      N s = N (x*y + -((b-t)*y)) := by rw [← eq]
      _ ≤ _ := (ultra _ _).trans (max_le_max le_rfl (by rwa [N.map_neg]))

omit ultra in
/-- Even when the two visits to a row use different pulses, only
the local sizes of the two gaps and the two costs matter. -/
theorem band {x y a b : R} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (left : x*y ≤ max (a^2) (max a b*y) ∧ a^2 ≤ max (x*y) (max a b*y))
    (right : x*y ≤ max (b^2) (max a b*x) ∧ b^2 ≤ max (x*y) (max a b*x)) :
    1 ≤ x*y ∧ x*y ≤ (max a b)^2 := by
  let h := max a b
  have first : 1 ≤ h := ha.trans (le_max_left _ _)
  have pos : 0 < h := zero_lt_one.trans_le first
  have cap : max (a^2) (b^2) = h^2 := by
    rcases le_total a b with ab | ba
    · rw [max_eq_right (pow_le_pow_left₀ (zero_le_one.trans ha) ab 2)]
      simp [h, max_eq_right ab]
    · rw [max_eq_left (pow_le_pow_left₀ (zero_le_one.trans hb) ba 2)]
      simp [h, max_eq_left ba]
  constructor
  · by_contra! small
    have lo : a^2 ≤ h*y :=
      (le_max_iff.mp left.2).resolve_left (not_le.mpr (small.trans_le (one_le_pow₀ ha)))
    have hi : b^2 ≤ h*x :=
      (le_max_iff.mp right.2).resolve_left (not_le.mpr (small.trans_le (one_le_pow₀ hb)))
    have bill : h^2 ≤ a^2*b^2 := by
      rw [← cap]
      exact max_le (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hb))
        (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ ha))
    have over := bill.trans (mul_le_mul lo hi (sq_nonneg _) (mul_nonneg pos.le hy))
    rw [show h*y*(h*x) = h^2*(x*y) by ring] at over
    exact (mul_lt_of_lt_one_right (pow_pos pos 2) small).not_ge over
  · by_contra! high
    have more : max (a^2) (b^2) < x*y := cap.trans_lt high
    have lo := (le_max_iff.mp left.1).resolve_left
      (not_le.mpr ((le_max_left _ _).trans_lt more))
    have hi := (le_max_iff.mp right.1).resolve_left
      (not_le.mpr ((le_max_right _ _).trans_lt more))
    have xp : 0 < x := hx.lt_of_ne fun e => by
      rw [← e, zero_mul] at high
      exact (sq_nonneg _).not_gt high
    have yp : 0 < y := hy.lt_of_ne fun e => by
      rw [← e, mul_zero] at high
      exact (sq_nonneg _).not_gt high
    have leftBound : x ≤ h := le_of_mul_le_mul_right lo yp
    have rightBound : y ≤ h := le_of_mul_le_mul_right ((mul_comm y x).trans_le hi) xp
    exact high.not_ge ((mul_le_mul leftBound rightBound hy pos.le).trans_eq (sq h).symm)

end Local

/-- The real window and the residue at 31 are disjoint for every
remaining exponent of the four primes. -/
theorem exclusion : ∀ (i j k : Fin 3) (n : Fin 4),
    let u := 1911^2 * 66100^n.val
    let v := 66100 * 11^i.val * 7669^j.val * 77291^k.val
    v < 4*u → u ≤ v → u % 31 ≠ v % 31 := by decide +kernel

/-- With an alternating seed, a cost supported by the first pure
center leaves only its own powers as normalized gaps. -/
theorem first : ∀ (i j a c : Fin 3) (b : Fin 5) (n : Fin 4),
    let u := 3^a.val * 7^b.val * 13^c.val * 66100^n.val
    let v := 66100 * 11^i.val * 7669^j.val
    v < 4*u → u ≤ v → u % 589 = v % 589 →
    a = 0 ∧ b = 0 ∧ c = 0 ∧ i = j ∧ n.val = i.val+1 := by decide +kernel

/-- The corresponding test for the second pure center. -/
theorem second : ∀ (k a c : Fin 3) (b : Fin 5) (n : Fin 4),
    let u := 3^a.val * 7^b.val * 13^c.val * 66100^n.val
    let v := 66100 * 77291^k.val
    v < 4*u → u ≤ v → u % 589 = v % 589 →
    a = 0 ∧ b = 0 ∧ c = 0 ∧ n.val = k.val+1 := by decide +kernel

end MatrixMortality.ClockToll
