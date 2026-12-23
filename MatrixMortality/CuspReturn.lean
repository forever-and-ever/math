import MatrixMortality.CuspShadow

/-!
# A return at all finite places

For a nonsingular matrix A with det A dividing tr(A)², the odd
powers divided by the appropriate determinant powers are integral.
Their coefficients in A and its adjugate follow a unimodular
two-term recurrence. A finite period gives an exact-determinant
representative of the adjugate modulo any prescribed integer.
-/

namespace MatrixMortality.Cusp

open scoped Matrix MatrixGroups
open PrimitiveResidue

variable {ι : Type*} {X : ι → Letter} {A M : Letter} {m q : ℤ}

/-- An integral companion with trace two less than the projective trace ratio. -/
private def wheelMatrix (q : ℤ) : Letter := !![q-2, -1; 1, 0]

private theorem period (det : M.det = 1) (nz : m ≠ 0) :
    ∃ j : ℕ, Fits m (M^(j+1)) 1 := by
  let : NeZero m.natAbs := ⟨(Int.natAbs_pos.mpr nz).ne'⟩
  let f := Int.castRingHom (ZMod m.natAbs)
  let g : SL(2, ZMod m.natAbs) := Matrix.SpecialLinearGroup.map f ⟨M, det⟩
  obtain ⟨j, pow⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos g).ne'
  have cycle : g^(j+1) = 1 := by simpa only [pow] using pow_orderOf_eq_one g
  have mapped : f.mapMatrix (M^(j+1)) = f.mapMatrix (1 : Letter) := by
    rw [map_pow, map_one]
    change (g.val)^(j+1) = 1
    rw [← Matrix.SpecialLinearGroup.coe_pow, cycle]
    rfl
  refine ⟨j, ?_⟩
  intro i k
  have mod : (↑((M^(j+1)) i k) : ZMod m.natAbs) = ↑((1 : Letter) i k) :=
    congrFun (congrFun mapped i) k
  exact (ZMod.intCast_eq_intCast_iff .. |>.mp mod).of_dvd (Int.dvd_natAbs.mpr (dvd_refl _))

private theorem prior (q : ℤ) (nz : m ≠ 0) :
    ∃ j : ℕ, (wheelMatrix q ^ j) 0 0 ≡ 0 [ZMOD m] ∧ (wheelMatrix q ^ j) 0 1 ≡ 1 [ZMOD m] := by
  obtain ⟨j, same⟩ := period (M := wheelMatrix q) (by simp [wheelMatrix, Matrix.det_fin_two]) nz
  let P := (wheelMatrix q)^j
  have right : -(P 0 0) ≡ 0 [ZMOD m] := by
    simpa [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, P, wheelMatrix] using same 0 1
  have left : P 0 0*(q-2)+P 0 1 ≡ 1 [ZMOD m] := by
    simpa [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, P, wheelMatrix] using same 0 0
  have zero : P 0 0 ≡ 0 [ZMOD m] := by simpa using right.neg
  exact ⟨j, zero, by simpa using left.sub (zero.mul_right (q-2))⟩

private theorem cube (ratio : A.trace^2 = A.det*q) :
    A*A^2 = A.det • ((q-2) • A - A.adjugate) := by
  have h : (A 0 0+A 1 1)^2 = (A 0 0*A 1 1-A 0 1*A 1 0)*q := by
    simpa only [Matrix.trace_fin_two, Matrix.det_fin_two] using ratio
  ext i j
  simp only [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
    Matrix.sub_apply, Matrix.adjugate_fin_two, Matrix.det_fin_two]
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination A 0 0 * h
  · linear_combination A 0 1 * h
  · linear_combination A 1 0 * h
  · linear_combination A 1 1 * h

private theorem oddPower (ratio : A.trace^2 = A.det*q) (j : ℕ) :
    A^(2*j+1) = A.det^j •
      ((wheelMatrix q ^ j) 0 0 • A + (wheelMatrix q ^ j) 0 1 • A.adjugate) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have step : A.adjugate*A^2 = A.det • A := by
      rw [pow_two, ← mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, one_mul]
    rw [show 2*(j+1)+1 = 2*j+1+2 by omega, pow_add, ih, Matrix.smul_mul, add_mul,
      Matrix.smul_mul, Matrix.smul_mul, cube ratio, step, pow_succ A.det, ← smul_smul,
      pow_succ (wheelMatrix q)]
    let P := wheelMatrix q ^ j
    have left : (P*wheelMatrix q) 0 0 = P 0 0 * (q-2)+P 0 1 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, wheelMatrix]
    have right : (P*wheelMatrix q) 0 1 = -(P 0 0) := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, wheelMatrix]
    rw [left, right, smul_comm (P 0 0) A.det, smul_comm (P 0 1) A.det, ← smul_add,
      smul_sub, smul_smul, add_smul, neg_smul]
    simp only [smul_smul]
    abel_nf

/-- A positive spelling of any compact return supplies its inverse
to every precision, with the determinant exactly right. -/
theorem shadowAdj (spell : Spells X A) (nz : A.det ≠ 0) (ratio : A.det ∣ A.trace^2) :
    Shadow X A.adjugate := by
  obtain ⟨q, eq⟩ := ratio
  intro m mn
  obtain ⟨j, left, right⟩ := prior q mn
  let R := (wheelMatrix q ^ j) 0 0 • A + (wheelMatrix q ^ j) 0 1 • A.adjugate
  have power : A^(2*j+1) = A.det^j • R := oddPower eq j
  have image : Spells X (A.det^j • R) := power ▸ spell.pow (2*j+1)
  refine ⟨R, ?_, ?_, image.drop (pow_ne_zero _ nz)⟩
  · have weights := congrArg Matrix.det power
    have det : A.det^(2*j+1) = (A.det^j)^2*R.det := by
      simpa only [Matrix.det_pow, Matrix.det_smul, Fintype.card_fin] using weights
    rw [Matrix.det_adjugate, Fintype.card_fin, show 2-1 = 1 by decide, pow_one]
    refine mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero j nz)) ?_
    rw [← det, ← pow_mul, mul_comm j 2, pow_succ]
  · intro i k
    change (wheelMatrix q ^ j) 0 0 * A i k + (wheelMatrix q ^ j) 0 1 * A.adjugate i k ≡
      A.adjugate i k [ZMOD m]
    simpa using (left.mul_right (A i k)).add (right.mul_right (A.adjugate i k))

private theorem detWord (nz : ∀ i, (X i).det ≠ 0) (w : List ι) :
    (wordProduct X w).det ≠ 0 := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [wordProduct_cons, Matrix.det_mul]
    exact mul_ne_zero (nz i) ih

private theorem cut (nz : ∀ i, (X i).det ≠ 0) (w : List ι)
    (back : Shadow X (wordProduct X w).adjugate) (i : ι) (inside : i ∈ w) :
    Shadow X (X i).adjugate := by
  obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp inside
  let L := wordProduct X u
  let R := wordProduct X v
  have eq : R*(wordProduct X (u++i::v)).adjugate*L =
      (R.det*L.det) • (X i).adjugate := by
    rw [wordProduct_append, wordProduct_cons]
    change R*(L*(X i*R)).adjugate*L = _
    rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, ← mul_assoc,
      ← mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, one_mul, mul_assoc,
      Matrix.adjugate_mul, Matrix.mul_smul, mul_one, smul_smul, mul_comm L.det]
  have wrap := ((Spells.word X v).shadow.mul back).mul (Spells.word X u).shadow
  exact Shadow.drop (eq ▸ wrap) (mul_ne_zero (detWord nz v) (detWord nz u))

/-- Each generator occurs in a positive word with integral
squared-trace to determinant ratio. Different letters may
use different words. -/
def Returns (X : ι → Letter) : Prop :=
  ∀ i, ∃ w : List ι, i ∈ w ∧ (wordProduct X w).det ∣ (wordProduct X w).trace^2

theorem rewind (nz : ∀ i, (X i).det ≠ 0) (returns : Returns X)
    (spell : Spells X A) : Shadow X A.adjugate := by
  have inverse (i : ι) : Shadow X (X i).adjugate := by
    obtain ⟨w, inside, ratio⟩ := returns i
    have back := shadowAdj (Spells.word X w) (detWord nz w) ratio
    exact cut nz w back i inside
  have anyWord (u : List ι) : Shadow X (wordProduct X u).adjugate := by
    induction u with
    | nil => simpa using (Spells.one X).shadow
    | cons i v ih =>
      rw [wordProduct_cons, Matrix.adjugate_mul_distrib]
      exact ih.mul (inverse i)
  obtain ⟨v, a, b, an, bn, spelled⟩ := spell
  have eq := congrArg Matrix.adjugate spelled
  have scales : a • (wordProduct X v).adjugate = b • A.adjugate := by
    simpa only [Matrix.adjugate_smul, Fintype.card_fin, show 2-1 = 1 by decide, pow_one] using eq
  exact Shadow.drop (scales ▸ (anyWord v).scale an) bn

private theorem transfer {B : Letter} {a b : ℤ} (nz : a ≠ 0) (link : a • A = b • B)
    (ratio : B.det ∣ B.trace^2) : A.det ∣ A.trace^2 := by
  obtain ⟨q, eq⟩ := ratio
  have det : a^2*A.det = b^2*B.det := by
    simpa only [Matrix.det_smul, Fintype.card_fin] using congrArg Matrix.det link
  have trace : a*A.trace = b*B.trace := by
    simpa only [Matrix.trace_smul, smul_eq_mul] using congrArg Matrix.trace link
  refine ⟨q, mul_left_cancel₀ (pow_ne_zero 2 nz) ?_⟩
  rw [← mul_pow, trace, mul_pow, ← mul_assoc, det, eq, mul_assoc]

private theorem close {B : Letter} (det : B.det = A.adjugate.det)
    (near : Fits A.det B A.adjugate) : (A*B).det ∣ (A*B).trace^2 := by
  have same := (show Fits A.det A A from fun _ _ => Int.ModEq.refl _).mul near
  have trace : (A*B).trace ≡ 0 [ZMOD A.det] := by
    rw [Matrix.trace_fin_two]
    have hit := (same 0 0).add (same 1 1)
    refine hit.trans (Int.modEq_zero_iff_dvd.mpr ?_)
    rw [Matrix.mul_adjugate]
    exact dvd_add (dvd_mul_right ..) (dvd_mul_right ..)
  rw [Matrix.det_mul, det, Matrix.det_adjugate, Fintype.card_fin, show 2-1 = 1 by decide,
    pow_one, ← pow_two]
  exact pow_dvd_pow_of_dvd (Int.modEq_zero_iff_dvd.mp trace) _

/-- Exact characterization: a single return word per generator is
necessary as well as sufficient for imitation at every precision. -/
theorem returns_iff (nz : ∀ i, (X i).det ≠ 0) :
    Returns X ↔ ∀ i, Shadow X (X i).adjugate := by
  constructor
  · intro returns i
    have single : Spells X (X i) := by simpa using Spells.word X [i]
    exact rewind nz returns single
  · intro inverse i
    obtain ⟨B, det, near, w, a, b, an, -, eq⟩ := inverse i _ (nz i)
    refine ⟨i::w, List.mem_cons_self, transfer (b := b) an ?_ (close det near)⟩
    rw [wordProduct_cons, ← Matrix.mul_smul, eq, Matrix.mul_smul]

end MatrixMortality.Cusp
