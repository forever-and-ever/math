import MatrixMortality.DivisorRatios

/-!
# Three parameters in a product of alternating shears

The end parameters solve for both entries of the top row and the
bottom left. No division by a growing determinant is needed. The
real sign test treats the negative reciprocal as well.
-/

namespace MatrixMortality.PacketSteering

open PrimeDepth

section Chart

variable {K : Type*} [CommRing K]

/-- The scaled product of a lower and an upper shear. -/
def packet (d y x : K) (z : K × K) : K × K :=
  (d*(z.1+x*z.2), y*(z.1+x*z.2)+d*z.2)

/-- Reciprocal with parameter D after an upper shift. -/
def gap (D x : K) (z : K × K) : K × K := (D*z.2, z.1+x*z.2)

/-- One pair of reciprocal gaps, including its scalar. -/
theorem pair {D d y b : K} (price : D*y = d*b) (x : K) (z : K × K) :
    d • gap D b (gap D x z) = D • packet d y x z := by
  refine Prod.ext ?_ ?_
  · simp only [Prod.smul_fst, gap, packet, smul_eq_mul]
    ring
  · simp only [Prod.smul_snd, gap, packet, smul_eq_mul]
    linear_combination -(z.1+x*z.2) * price

/-- A gap multiplies the two fixed-point displacement forms by
different scalars. The quotient of the factors measures progress
between the two balls. -/
theorem displacements {a b k D : K} (sum : a+b = -k) (mul : a*b = -D)
    (z : K × K) :
    let w := gap D k z
    w.1 - a*w.2 = -a*(z.1-a*z.2) ∧ w.1 - b*w.2 = -b*(z.1-b*z.2) := by
  unfold gap
  constructor
  · dsimp
    linear_combination z.2 * mul - (a*z.2) * sum
  · dsimp
    linear_combination z.2 * mul - (b*z.2) * sum

end Chart

section Pivot

variable {K : Type*} [Field K]

/-- The middle determinant may have arbitrary order at the prime.
Only c and u occur as divisors in the solution for x,w,y. -/
theorem steer {a b c f u v l t d : K} (pivot : c ≠ 0) (target : u ≠ 0)
    (det : u*t-v*l = d*(a*f-b*c)) (z : K × K) :
    let x := (u-a)/c
    let w := (v-b-x*f)/u
    let y := (l-d*c)/u
    let h := upper w z
    packet d y x (a*h.1+b*h.2, c*h.1+f*h.2) =
      (d*(u*z.1+v*z.2), l*z.1+t*z.2) := by
  let x := (u-a)/c
  let w := (v-b-x*f)/u
  let y := (l-d*c)/u
  have first : a+x*c = u := by
    unfold x
    field_simp
    ring
  have second : b+x*f+u*w = v := by
    unfold w
    field_simp
    ring
  have third : d*c+y*u = l := by
    unfold y
    field_simp
    ring
  have last : d*(c*w+f)+y*v = t := by
    refine mul_left_cancel₀ target ?_
    linear_combination d*c * second - d*f * first + v * third - det
  have top :
      a*(z.1+w*z.2)+b*z.2+x*(c*(z.1+w*z.2)+f*z.2) = u*z.1+v*z.2 := by
    linear_combination (z.1+w*z.2) * first + z.2 * second
  change (d*(a*(z.1+w*z.2)+b*z.2+x*(c*(z.1+w*z.2)+f*z.2)),
    y*(a*(z.1+w*z.2)+b*z.2+x*(c*(z.1+w*z.2)+f*z.2)) +
    d*(c*(z.1+w*z.2)+f*z.2)) = _
  rw [top]
  exact Prod.ext rfl (by dsimp; linear_combination z.1 * third + z.2 * last)

end Pivot

section Signs

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The other real window in the four-shear factorization: the real
lift has negative entries and the two lower shifts must be negative. -/
theorem negative {A B C D S R H j : K} (det : A*D-B*C = S^2) (cut : H = B*R-j*D)
    (s : 0 < S) (r : 0 < R) (h : 0 < H) (b : B < 0) (d : D < 0)
    (window : (D-S)*S*R < C*H) :
    0 < j ∧ (D-S)*R < 0 ∧ (A-S)*R-j*C < 0 := by
  have start : j*D < 0 := by linarith only [cut, h, mul_neg_of_neg_of_pos b r]
  have stop : 0 < ((A-S)*R-j*C)*D := by
    have eq : ((A-S)*R-j*C)*D = C*H-(D-S)*S*R := by
      linear_combination R * det - C * cut
    exact eq.symm ▸ sub_pos.mpr window
  exact ⟨pos_of_mul_neg_left start d.le, mul_neg_of_neg_of_pos (sub_neg.mpr (d.trans s)) r,
    neg_of_mul_pos_left stop d.le⟩

end Signs

end MatrixMortality.PacketSteering
