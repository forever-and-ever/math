import MatrixMortality.PrimitiveResidue

/-!
# Bounding a projective height peak from both ends

At a primitive middle column y of a walk with blocks A then B, the
cancellations in adj(A)y and By have no common prime unless that prime
divides every entry of BA. A test on coprime determinant divisors can
therefore compare real growth with the possible cancellations.
-/

namespace MatrixMortality.Peak
open PrimitiveResidue
open scoped Matrix

/-- No integer greater than one divides all four entries. -/
def Reduced (W : Letter) :=
  ∀ d : ℕ, (∀ i j, (d : ℤ) ∣ W i j) → d = 1

variable {A B : Letter} {y : Column}

/-- Any common divisor at a primitive seam divides the whole product. -/
theorem seam (v : Primitive y) {d : ℤ}
    (left : ∀ k, d ∣ (A.adjugate *ᵥ y) k) (right : ∀ k, d ∣ (B *ᵥ y) k)
    (i j : Fin 2) : d ∣ (B*A) i j := by
  have wedge : d ∣ y 0 * A 1 j - y 1 * A 0 j := by
    fin_cases j
    · have eq : y 0 * A 1 0 - y 1 * A 0 0 = -(A.adjugate *ᵥ y) 1 := by
        simp [Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
      exact (congrArg (fun z => d ∣ z) eq).mpr (dvd_neg.mpr (left 1))
    · have eq : y 0 * A 1 1 - y 1 * A 0 1 = (A.adjugate *ᵥ y) 0 := by
        simp [Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
      exact (congrArg (fun z => d ∣ z) eq).mpr (left 0)
  obtain ⟨s,t,unit⟩ := (primitive_iff _).mp v
  have expand : (B*A) i j =
      (B *ᵥ y) i * (s*A 0 j + t*A 1 j) +
      (B i 1*s - B i 0*t) * (y 0*A 1 j - y 1*A 0 j) := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (B i 0*A 0 j + B i 1*A 1 j) * unit.symm
  rw [expand]
  exact dvd_add (dvd_mul_of_dvd_left (right i) _) (dvd_mul_of_dvd_right wedge _)

/-- A primitive two-block product forces the backward and forward
cancellations at its seam to be coprime. -/
theorem coprime (v : Primitive y) (h : Reduced (B*A)) :
    (content (A.adjugate *ᵥ y)).Coprime (content (B *ᵥ y)) := by
  refine Nat.coprime_iff_gcd_eq_one.mpr (h _ (seam v (fun k => ?_) (fun k => ?_)))
  · exact dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) (content_dvd _ k)
  · exact dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) (content_dvd _ k)

/-- Sum height on an integral column. Apply to a primitive representative. -/
def height (x : Column) := (x 0).natAbs + (x 1).natAbs

/-- Column sum of absolute values. -/
def mass (W : Letter) (j : Fin 2) := (W 0 j).natAbs + (W 1 j).natAbs

/-- Upper growth in the sum norm. -/
def high (W : Letter) := max (mass W 0) (mass W 1)

/-- Lower growth on the nonnegative cone of a nonnegative matrix. -/
def low (W : Letter) := min (mass W 0) (mass W 1)

private theorem scale (k : ℤ) (x : Column) : height (k • x) = k.natAbs * height x := by
  simp [height, Int.natAbs_mul, mul_add]

theorem upper (A : Letter) (x : Column) :
    height (A *ᵥ x) ≤ high A * height x := by
  have row (i : Fin 2) : ((A *ᵥ x) i).natAbs ≤
      (A i 0).natAbs * (x 0).natAbs + (A i 1).natAbs * (x 1).natAbs := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ← Int.natAbs_mul]
    exact Int.natAbs_add_le _ _
  calc
    _ ≤ mass A 0 * (x 0).natAbs + mass A 1 * (x 1).natAbs := by
      unfold height mass
      rw [add_mul, add_mul, add_add_add_comm]
      exact Nat.add_le_add (row 0) (row 1)
    _ ≤ high A * height x := by
      rw [height, mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_left ..))
        (Nat.mul_le_mul_right _ (le_max_right ..))

theorem lower (pos : ∀ i j, 0 ≤ B i j) (cone : ∀ i, 0 ≤ y i) :
    low B * height y ≤ height (B *ᵥ y) := by
  have row (i : Fin 2) : ((B *ᵥ y) i).natAbs =
      (B i 0).natAbs * (y 0).natAbs + (B i 1).natAbs * (y 1).natAbs := by
    have good (j) := mul_nonneg (pos i j) (cone j)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact Int.ofNat_inj.mp (by
      rw [Int.natAbs_of_nonneg (add_nonneg (good 0) (good 1)), Int.natCast_add, Int.natCast_mul,
        Int.natCast_mul, Int.natAbs_of_nonneg (pos i 0), Int.natAbs_of_nonneg (pos i 1),
        Int.natAbs_of_nonneg (cone 0), Int.natAbs_of_nonneg (cone 1)])
  calc
    _ ≤ mass B 0 * (y 0).natAbs + mass B 1 * (y 1).natAbs := by
      rw [height, mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (min_le_left ..))
        (Nat.mul_le_mul_right _ (min_le_right ..))
    _ = height (B *ᵥ y) := by
      unfold height mass
      rw [row 0, row 1, add_mul, add_mul, add_add_add_comm]

/-- Checkable on the divisor lists of the two determinants. -/
def Test (K : ℕ) (A B : Letter) :=
  ∀ d e : ℕ, d ∣ A.det.natAbs → e ∣ B.det.natAbs → d.Coprime e →
    d * high A ≤ K * A.det.natAbs ∨ e ≤ K * low B

/-- The earlier endpoint is recovered by the adjugate. At a nonnegative
middle column the divisor test bounds height in terms of one endpoint. -/
theorem bound {K : ℕ} (v : Primitive y) (h : Reduced (B*A)) (a : A.det ≠ 0)
    (b : B.det ≠ 0) (pos : ∀ i j, 0 ≤ B i j) (cone : ∀ i, 0 ≤ y i)
    (test : Test K A B) :
    height y ≤ K * max (height (trim (A.adjugate *ᵥ y))) (height (trim (B *ᵥ y))) := by
  let x := trim (A.adjugate *ᵥ y)
  let z := trim (B *ᵥ y)
  let d := content (A.adjugate *ᵥ y)
  let e := content (B *ᵥ y)
  have dl : d ∣ A.det.natAbs := by
    simpa [d, Matrix.det_adjugate] using Int.natAbs_dvd_natAbs.mpr (content_dvd_det v A.adjugate)
  have er : e ∣ B.det.natAbs := by
    simpa [e] using Int.natAbs_dvd_natAbs.mpr (content_dvd_det v B)
  rcases test d e dl er (coprime v h) with before | after
  · have step : (d : ℤ) • (A *ᵥ x) = A.det • y := by
      rw [← Matrix.mulVec_smul, show (d : ℤ) • x = _ from trim_spec _, Matrix.mulVec_mulVec,
        Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    have cost : A.det.natAbs * height y = d * height (A *ᵥ x) := by
      rw [← scale, ← step, scale, Int.natAbs_natCast]
    refine Nat.le_of_mul_le_mul_left ?_ (Int.natAbs_pos.mpr a)
    calc
      _ = d * height (A *ᵥ x) := cost
      _ ≤ d * (high A * height x) := Nat.mul_le_mul_left _ (upper ..)
      _ = (d * high A) * height x := (mul_assoc ..).symm
      _ ≤ (K * A.det.natAbs) * max (height x) (height z) :=
        Nat.mul_le_mul before (le_max_left ..)
      _ = _ := by rw [mul_comm K A.det.natAbs, mul_assoc]
  · have cost : height (B *ᵥ y) = e * height z := by
      rw [← Int.natAbs_natCast e, ← scale, show (e : ℤ) • z = _ from trim_spec _]
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < e from content_pos (image_ne v b))
    calc
      _ ≤ K * low B * height y := Nat.mul_le_mul_right _ after
      _ = K * (low B * height y) := mul_assoc ..
      _ ≤ K * height (B *ᵥ y) := Nat.mul_le_mul_left _ (lower pos cone)
      _ = K * (e * height z) := by rw [cost]
      _ ≤ e * (K * max (height x) (height z)) := by
        rw [mul_left_comm]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le_max_right ..))

end MatrixMortality.Peak
