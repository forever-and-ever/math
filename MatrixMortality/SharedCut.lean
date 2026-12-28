import MatrixMortality.Peak

/-!
# Height at a cut with little real cancellation

Control the middle column by either end separately, or by both at
once. In the joint estimate the matrix product must be taken before
content removal. No positive cone is needed.
-/

namespace MatrixMortality.SharedCut

open PrimitiveResidue Peak
open scoped Matrix

private theorem rate (A : Letter) (j : Fin 2) : mass A j ≤ high A := by
  fin_cases j
  · exact le_max_left ..
  · exact le_max_right ..

private def wedge (A : Letter) (y : Column) (j : Fin 2) :=
  y 0 * A 1 j - y 1 * A 0 j

private theorem crossed (A : Letter) (y : Column) (j : Fin 2) :
    (wedge A y j).natAbs ≤ height (A.adjugate *ᵥ y) := by
  fin_cases j
  · have eq : wedge A y 0 = -(A.adjugate *ᵥ y) 1 := by
      simp [wedge, Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    change (wedge A y 0).natAbs ≤ _
    rw [eq, Int.natAbs_neg]
    exact Nat.le_add_left ..
  · have eq : wedge A y 1 = (A.adjugate *ᵥ y) 0 := by
      simp [wedge, Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    change (wedge A y 1).natAbs ≤ _
    rw [eq]
    exact Nat.le_add_right ..

private theorem charge (A B : Letter) (y : Column) (j : Fin 2) :
    mass (B*A) j * height y ≤
      high A * height (B *ᵥ y) + 2 * high B * height (A.adjugate *ᵥ y) := by
  have row (i : Fin 2) : ((B*A) i j).natAbs * height y ≤
      mass A j * ((B *ᵥ y) i).natAbs +
        ((B i 0).natAbs + (B i 1).natAbs) * (wedge A y j).natAbs := by
    have top : (B*A) i j * y 0 = A 0 j * (B *ᵥ y) i + B i 1 * wedge A y j := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, wedge]
      ring
    have bot : (B*A) i j * y 1 = A 1 j * (B *ᵥ y) i - B i 0 * wedge A y j := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, wedge]
      ring
    have first := Int.natAbs_add_le (A 0 j * (B *ᵥ y) i) (B i 1 * wedge A y j)
    have last := Int.natAbs_sub_le (A 1 j * (B *ᵥ y) i) (B i 0 * wedge A y j)
    rw [← top, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul] at first
    rw [← bot, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul] at last
    unfold mass height
    rw [add_mul, add_mul, mul_add]
    omega
  have pair : mass B 0 + mass B 1 ≤ 2 * high B := by
    rw [two_mul]
    exact Nat.add_le_add (rate ..) (rate ..)
  calc
    _ ≤ mass A j * height (B *ᵥ y) + (mass B 0 + mass B 1) * (wedge A y j).natAbs := by
      have left := row 0
      have right := row 1
      simp only [height, mass, mul_add, add_mul] at left right ⊢
      omega
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ (rate ..)) (Nat.mul_le_mul pair (crossed ..))

/-- A real product estimate in the sum norm, valid at every direction. -/
theorem product (A B : Letter) (y : Column) :
    high (B*A) * height y ≤
      high A * height (B *ᵥ y) + 2 * high B * height (A.adjugate *ᵥ y) := by
  rcases le_total (mass (B*A) 0) (mass (B*A) 1) with le | ge
  · rw [high, max_eq_right le]
    exact charge A B y 1
  · rw [high, max_eq_left ge]
    exact charge A B y 0

private theorem scaled (s : ℤ) (x : Column) : height (s • x) = s.natAbs * height x := by
  simp [height, Int.natAbs_mul, mul_add]

private theorem original (x : Column) : height x = content x * height (trim x) := by
  simpa only [trim_spec, Int.natAbs_natCast] using scaled (content x : ℤ) (trim x)

private theorem single {A : Letter} (y : Column) {K : ℕ} (nz : A.det ≠ 0)
    (test : content (A.adjugate *ᵥ y) * high A ≤ K * A.det.natAbs) :
    height y ≤ K * height (trim (A.adjugate *ᵥ y)) := by
  let w := A.adjugate *ᵥ y
  have eq : A *ᵥ w = A.det • y := by
    unfold w
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  refine Nat.le_of_mul_le_mul_left ?_ (Int.natAbs_pos.mpr nz)
  calc
    _ = height (A *ᵥ w) := by rw [eq, scaled]
    _ ≤ high A * height w := upper ..
    _ = content w * high A * height (trim w) := by rw [original w]; ring
    _ ≤ K * A.det.natAbs * height (trim w) := Nat.mul_le_mul_right _ test
    _ = _ := by rw [mul_comm K, mul_assoc]

/-- Either norm upper bound or a joint bound on the two charges suffices. -/
theorem bound {A B : Letter} (y : Column) {K : ℕ} (a : A.det ≠ 0) (b : B.det ≠ 0)
    (nz : 0 < high (B*A))
    (test : content (A.adjugate *ᵥ y) * high A ≤ K * A.det.natAbs ∨
      content (B *ᵥ y) * high B.adjugate ≤ K * B.det.natAbs ∨
      high A * content (B *ᵥ y) + 2 * high B * content (A.adjugate *ᵥ y) ≤ K * high (B*A)) :
    height y ≤ K * max (height (trim (A.adjugate *ᵥ y))) (height (trim (B *ᵥ y))) := by
  rcases test with left | right | joint
  · exact (single y a left).trans (Nat.mul_le_mul_left _ (le_max_left ..))
  · have det : B.adjugate.det = B.det := by simp [Matrix.det_adjugate]
    have flip : B.adjugate.adjugate = B := by simp [Matrix.adjugate_adjugate B (by decide)]
    have h := single (A := B.adjugate) y (K := K) (det ▸ b) (by rw [det, flip]; exact right)
    rw [flip] at h
    exact h.trans (Nat.mul_le_mul_left _ (le_max_right ..))
  · let u := A.adjugate *ᵥ y
    let v := B *ᵥ y
    let H := max (height (trim u)) (height (trim v))
    refine Nat.le_of_mul_le_mul_left ?_ nz
    calc
      _ ≤ high A * height v + 2 * high B * height u := product A B y
      _ ≤ (high A * content v + 2 * high B * content u) * H := by
        rw [original u, original v, add_mul, mul_assoc (high A), mul_assoc (2 * high B)]
        exact Nat.add_le_add
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le_max_right ..)))
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le_max_left ..)))
      _ ≤ K * high (B*A) * H := Nat.mul_le_mul_right _ joint
      _ = _ := by rw [mul_comm K, mul_assoc]

section Tree

variable {V : Type*} (d : V → V → ℕ) (L : ℕ)

/-- A chain of jumps of at most L using positions in S. -/
inductive Chain (S : Set V) : V → V → Prop
  | here {x} : x ∈ S → Chain S x x
  | jump {x y z} : x ∈ S → d x y ≤ L → Chain S y z → Chain S x z

private theorem Chain.first {d : V → V → ℕ} {L : ℕ} {S : Set V} {x y : V}
    (path : Chain d L S x y) : x ∈ S := by
  cases path with
  | here hx => exact hx
  | jump hx _ _ => exact hx

/-- A cut on a tree geodesic between two ends is close to every
bounded-step chain between them, including one traced at another place. -/
theorem meet (refl : ∀ v, d v v = 0) (symm : ∀ v w, d v w = d w v)
    (four : ∀ a b c e, d a b + d c e ≤ max (d a c + d b e) (d a e + d b c))
    {S : Set V} {s t u : V} (path : Chain d L S s t)
    (cut : d s u + d u t = d s t) :
    ∃ z ∈ S, d u z ≤ L := by
  by_cases close : d u s ≤ L
  · exact ⟨s, path.first, close⟩
  have seek {x : V} (tail : Chain d L S x t)
      (early : d s x + d u t < d t x + d s u) : ∃ z ∈ S, d u z ≤ L := by
    clear path
    induction tail with
    | here _ =>
      rw [refl] at early
      omega
    | @jump x y t hx step _ ih =>
      by_cases small : d s y + d u t < d t y + d s u
      · exact ih cut small
      have cross := four s y t x
      rw [symm y x, symm y t] at cross
      have prev := four u x s t
      have next := four u y s t
      rw [symm x t, symm x s, symm u s] at prev
      rw [symm y t, symm y s, symm u s] at next
      exact ⟨x, hx, by omega⟩
  refine seek path ?_
  rw [refl, symm t s, symm s u]
  rw [symm s u] at cut
  omega

end Tree

end MatrixMortality.SharedCut
