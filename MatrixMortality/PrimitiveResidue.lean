import MatrixMortality.ShearEuclidean

/-!
# Primitive columns modulo a level

Equal residues of primitive columns can be joined by an integral determinant-one
matrix congruent to the identity. For a nonsingular integral letter, the content
of an image divides the determinant. Thus the normalized output modulo a level
is determined by the input modulo the level times the absolute determinant.
-/

set_option autoImplicit false

namespace MatrixMortality.PrimitiveResidue

open scoped Matrix

/-- An integral homogeneous representative, before any common factor is removed. -/
abbrev Column := Fin 2 → ℤ

/-- An integral matrix acting on columns from the left. -/
abbrev Letter := Square (Fin 2) ℤ

/-- Residue of a column; signs are kept separate. -/
abbrev Color (m : ℕ) := Fin 2 → ZMod m

/-- Reduce the coordinates without dividing by their common factor. -/
def color (m : ℕ) (v : Column) : Color m := fun i => v i

/-- Largest positive common factor, with value zero on the zero column. -/
def content (v : Column) : ℕ := Int.gcd (v 0) (v 1)

/-- Divide by the content, retaining the sign of the vector. -/
def trim (v : Column) : Column := fun i => v i / (content v : ℤ)

/-- A nonzero pair on which no common factor remains. -/
def Primitive (v : Column) : Prop := content v = 1

theorem primitive_iff (v : Column) : Primitive v ↔ IsCoprime (v 0) (v 1) :=
  Int.isCoprime_iff_gcd_eq_one.symm

theorem Primitive.ne {v : Column} (p : Primitive v) : v ≠ 0 := by
  intro z
  have bad : content (0 : Column) = 1 := z ▸ p
  simp [content] at bad

theorem content_pos {v : Column} (nz : v ≠ 0) : 0 < content v := by
  refine Int.gcd_pos_iff.mpr (or_iff_not_imp_left.mpr fun h z => nz ?_)
  funext i
  fin_cases i
  · exact not_not.mp h
  · exact z

theorem content_dvd (v : Column) (i : Fin 2) : (content v : ℤ) ∣ v i := by
  fin_cases i
  · exact Int.gcd_dvd_left _ _
  · exact Int.gcd_dvd_right _ _

theorem trim_spec (v : Column) : (content v : ℤ) • trim v = v :=
  funext fun i => Int.mul_ediv_cancel' (content_dvd v i)

theorem trim_primitive {v : Column} (nz : v ≠ 0) : Primitive (trim v) :=
  Int.gcd_div_gcd_div_gcd (content_pos nz)

private def mate (v : Column) : Column :=
  ![-Int.gcdB (v 0) (v 1), Int.gcdA (v 0) (v 1)]

private def frame (v w : Column) : Letter := !![v 0, w 0; v 1, w 1]

private theorem det_mate (v : Column) : (frame v (mate v)).det = (content v : ℤ) := by
  simp [frame, mate, content, Matrix.det_fin_two, Int.gcd_eq_gcd_ab]
  ring

private theorem det_trim (v : Column) (nz : v ≠ 0) : (frame (trim v) (mate v)).det = 1 := by
  have pos : (content v : ℤ) ≠ 0 := by exact_mod_cast (content_pos nz).ne'
  apply Int.eq_of_mul_eq_mul_left pos
  have h (i : Fin 2) : (content v : ℤ) * trim v i = v i := congrFun (trim_spec v) i
  rw [mul_one, Matrix.det_fin_two, mul_sub]
  change (content v : ℤ) * (trim v 0 * mate v 1) -
    (content v : ℤ) * (mate v 0 * trim v 1) = _
  rw [← mul_assoc, h, mul_left_comm (content v : ℤ), h]
  simpa [Matrix.det_fin_two, frame] using det_mate v

private theorem color_iff {m : ℕ} {v w : Column} :
    color m v = color m w ↔ ∀ i, v i ≡ w i [ZMOD (m : ℤ)] := by
  simp only [funext_iff, color, ZMod.intCast_eq_intCast_iff]

private theorem det_congr {m : ℕ} {v w : Column} (same : color m v = color m w)
    (u : Column) :
    (frame v u).det ≡ (frame w u).det [ZMOD (m : ℤ)] := by
  have e := color_iff.mp same
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  exact ((e 0).mul_right (u 1)).sub ((e 1).mul_left (u 0))

/-- The principal subgroup acts transitively on each nonempty primitive fiber. -/
theorem connector {m : ℕ} {v w : Column}
    (pv : Primitive v) (pw : Primitive w) (same : color m v = color m w) :
    ∃ A : Letter, A.det = 1 ∧
      (∀ i j, (A i j : ZMod m) = ((1 : Letter) i j : ZMod m)) ∧ A *ᵥ v = w := by
  let u := mate v
  let a := 1 - (frame w u).det
  let z := u + a • mate w
  have first : (frame v u).det = 1 := by rw [det_mate, pv, Nat.cast_one]
  have second : (frame w (mate w)).det = 1 := by rw [det_mate, pw, Nat.cast_one]
  have fixed : (frame w z).det = 1 := by
    have expansion : (frame w z).det = (frame w u).det + a * (frame w (mate w)).det := by
      simp [frame, Matrix.det_fin_two, z]
      ring
    rw [expansion, second, mul_one]
    exact add_sub_cancel _ _
  have a0 : (a : ZMod m) = 0 := by
    have h := (ZMod.intCast_eq_intCast_iff _ _ m).mpr (det_congr same u)
    rw [first, Int.cast_one] at h
    simp [a, ← h]
  have equal : (frame w z).map (Int.castRingHom (ZMod m)) =
      (frame v u).map (Int.castRingHom (ZMod m)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [frame, z, a0, show (w 0 : ZMod m) = v 0 from congrFun same.symm 0,
        show (w 1 : ZMod m) = v 1 from congrFun same.symm 1]
  refine ⟨frame w z * (frame v u).adjugate, ?_, ?_, ?_⟩
  · rw [Matrix.det_mul, fixed, Matrix.det_adjugate, first, one_pow, one_mul]
  · have id : frame v u * (frame v u).adjugate = 1 := by
      rw [Matrix.mul_adjugate, first, one_smul]
    have h : (frame w z * (frame v u).adjugate).map (Int.castRingHom (ZMod m)) =
        (1 : Letter).map (Int.castRingHom (ZMod m)) := by
      rw [Matrix.map_mul, equal, ← Matrix.map_mul, id]
    exact fun i j => congrFun (congrFun h i) j
  · have col (x y : Column) : frame x y *ᵥ ![1, 0] = x := by
      funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, frame]
    have cancel : (frame v u).adjugate *ᵥ v = ![1, 0] := by
      have h := Matrix.mulVec_mulVec ![1, 0] (frame v u).adjugate (frame v u)
      rwa [col, Matrix.adjugate_mul, first, one_smul, Matrix.one_mulVec] at h
    rw [← Matrix.mulVec_mulVec, cancel, col]

/-- If a primitive input loses a common factor, that factor divides the determinant. -/
theorem content_dvd_det {v : Column} (p : Primitive v) (A : Letter) :
    (content (A *ᵥ v) : ℤ) ∣ A.det := by
  let y := A *ᵥ v
  let u := A.adjugate *ᵥ trim y
  have eq : (content y : ℤ) • u = A.det • v := by
    dsimp only [u]
    rw [← Matrix.mulVec_smul, trim_spec]
    rw [show y = A *ᵥ v from rfl, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  obtain ⟨s, t, h⟩ := (primitive_iff v).mp p
  have row (i : Fin 2) : (content y : ℤ) * u i = A.det * v i := congrFun eq i
  refine ⟨s * u 0 + t * u 1, ?_⟩
  change A.det = (content y : ℤ) * _
  linear_combination A.det * h.symm - s * row 0 - t * row 1

theorem image_ne {v : Column} (p : Primitive v) {A : Letter} (nz : A.det ≠ 0) :
    A *ᵥ v ≠ 0 := by
  intro h
  have loss := content_dvd_det p A
  rw [h] at loss
  exact nz (by simpa [content] using loss)

/-- A nonzero vector representing any prescribed residue. -/
private def base {n : ℕ} (r : Color n) : Column :=
  ![(r 0).val + (n : ℤ), (r 1).val]

/-- Add a multiple of a Bézout column. The result is primitive whenever
the residue has even one primitive representative. -/
def lift {n : ℕ} (r : Color n) : Column := base r + (n : ℤ) • mate (base r)

private theorem base_color {n : ℕ} [NeZero n] (r : Color n) : color n (base r) = r := by
  funext i
  fin_cases i <;> simp [color, base]

theorem lift_color {n : ℕ} [NeZero n] (r : Color n) : color n (lift r) = r := by
  funext i
  have h : ((base r i : ℤ) : ZMod n) = r i := congrFun (base_color r) i
  simp [color, lift, h]

theorem lift_primitive {n : ℕ} [NeZero n] {v : Column} (p : Primitive v) :
    Primitive (lift (color n v)) := by
  let x := base (color n v)
  have xne : x ≠ 0 := by
    intro h
    have first : ((color n v 0).val : ℤ) + n = 0 := congrFun h 0
    have nz : n ≠ 0 := NeZero.ne n
    omega
  have cop : IsCoprime (content x : ℤ) (n : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_one_iff]
    intro d dx dn
    have h (i : Fin 2) : d ∣ v i := by
      have e := color_iff.mp (base_color (color n v)) i
      exact (e.of_dvd dn).dvd_iff.mp (dx.trans (content_dvd x i))
    exact ((primitive_iff v).mp p).isUnit_of_dvd' (h 0) (h 1) |>.dvd
  let A : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨frame (trim x) (mate x), det_trim x xne⟩
  let w : Column := ![(content x : ℤ), (n : ℤ)]
  have q : IsCoprime (w 0) (w 1) := cop
  have eq : (A : Letter) *ᵥ w = lift (color n v) := by
    have h (i : Fin 2) : trim x i * (content x : ℤ) = x i :=
      Int.ediv_mul_cancel (content_dvd x i)
    change frame (trim x) (mate x) *ᵥ w = x + (n : ℤ) • mate x
    funext i
    fin_cases i <;> simp [frame, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h,
      mul_comm (n : ℤ)]
  rw [primitive_iff, ← eq]
  exact q.mulVecSL A

/-- Precision required before application of a particular letter. -/
def level (m : ℕ) (A : Letter) : ℕ := A.det.natAbs * m

theorem level_pos {m : ℕ} [NeZero m] {A : Letter} (nz : A.det ≠ 0) :
    NeZero (level m A) :=
  ⟨mul_ne_zero (Int.natAbs_ne_zero.mpr nz) (NeZero.ne m)⟩

theorem reduce_color {m : ℕ} {v w : Column} {A : Letter}
    (h : color (level m A) v = color (level m A) w) : color m v = color m w := by
  refine color_iff.mpr fun i => (color_iff.mp h i).of_dvd ?_
  exact Int.natCast_dvd_natCast.mpr (dvd_mul_left _ _)

private theorem sharper {m : ℕ} {v w : Column} {A : Letter}
    (h : color (level m A) v = color (level m A) w)
    (d : ℤ) (hd : d ∣ A.det) (i : Fin 2) :
    (A *ᵥ v) i ≡ (A *ᵥ w) i [ZMOD d * m] := by
  have lower : d * m ∣ (level m A : ℤ) := by
    rw [level, Nat.cast_mul]
    exact mul_dvd_mul_right (Int.dvd_natAbs.mpr hd) _
  have row (j : Fin 2) := ((color_iff.mp h j).of_dvd lower).mul_left (A i j)
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact (row 0).add (row 1)

private theorem loss_dvd {m : ℕ} {v w : Column} {A : Letter} (p : Primitive v)
    (h : color (level m A) v = color (level m A) w) :
    content (A *ᵥ v) ∣ content (A *ᵥ w) := by
  have step (i : Fin 2) : (content (A *ᵥ v) : ℤ) ∣ (A *ᵥ w) i :=
    ((sharper h _ (content_dvd_det p A) i).of_dvd (dvd_mul_right _ _)).dvd_iff.mp
      (content_dvd _ _)
  exact Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd (step 0) (step 1))

/-- Even at primes dividing the determinant, normalization costs at most
one determinant's worth of precision. -/
theorem image_color {m : ℕ} {v w : Column} {A : Letter} (nz : A.det ≠ 0)
    (pv : Primitive v) (pw : Primitive w)
    (h : color (level m A) v = color (level m A) w) :
    color m (trim (A *ᵥ v)) = color m (trim (A *ᵥ w)) := by
  have same := Nat.dvd_antisymm (loss_dvd pv h) (loss_dvd pw h.symm)
  have nzg : (content (A *ᵥ v) : ℤ) ≠ 0 := by
    exact_mod_cast (content_pos (image_ne pv nz)).ne'
  refine color_iff.mpr fun i => Int.modEq_iff_dvd.mpr ?_
  have sub := Int.modEq_iff_dvd.mp (sharper h _ (content_dvd_det pv A) i)
  have cancel (u : Column) : (content u : ℤ) * trim u i = u i := congrFun (trim_spec u) i
  refine (mul_dvd_mul_iff_left nzg).mp ?_
  rw [mul_sub, cancel, same, cancel, ← same]
  exact sub

end MatrixMortality.PrimitiveResidue
