import Mathlib.Data.Fintype.Pi
import MatrixMortality.PrimitiveResidue
import MatrixMortality.TerminalTile

/-!
# A finite test for positive planar incidence

A color is the reduction of a primitive column. Edges are computed from
one lift of each finer residue, including at bad determinant primes. The
finite test rejects only unreachable targets. It is exact when the monoid
joins all primitive columns of each color projectively.
-/

set_option autoImplicit false

namespace MatrixMortality.ResidueOrbit

open scoped Matrix
open PrimitiveResidue

variable {ι : Type*} {X : ι → Letter} {m : ℕ} {s t u : Column}

/-- Positive words, with the empty product allowed. Signs belong to the
scale, not the choice of word. -/
def Carries (X : ι → Letter) (s t : Column) : Prop :=
  ∃ w : List ι, ∃ k : ℤ, k ≠ 0 ∧ wordProduct X w *ᵥ s = k • t

/-- A spelling may depend on both endpoints, even for a fixed matrix
taking one to the other. -/
def Joins (X : ι → Letter) (m : ℕ) : Prop :=
  ∀ ⦃s t : Column⦄, Primitive s → Primitive t → color m s = color m t → Carries X s t

/-- No inverse letters are added. Each required matrix must have an actual
spelling in the monoid, up to a nonzero integral multiple. -/
def Covers (X : ι → Letter) (m : ℕ) : Prop :=
  ∀ A : Letter, A.det = 1 →
    (∀ i j, (A i j : ZMod m) = ((1 : Letter) i j : ZMod m)) →
      ∃ w : List ι, ∃ k : ℤ, k ≠ 0 ∧ wordProduct X w = k • A

theorem Carries.trans (h : Carries X s u) (g : Carries X u t) : Carries X s t := by
  obtain ⟨w, k, nz, hw⟩ := h
  obtain ⟨v, l, ne, hv⟩ := g
  refine ⟨v ++ w, k * l, mul_ne_zero nz ne, ?_⟩
  rw [wordProduct_append, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_smul, hv, smul_smul]

theorem Covers.joins (h : Covers X m) : Joins X m := by
  intro s t ps pt same
  obtain ⟨A, det, level, send⟩ := connector ps pt same
  obtain ⟨w, k, nz, eq⟩ := h A det level
  exact ⟨w, k, nz, by rw [eq, Matrix.smul_mulVec, send]⟩

/-- A closed set in the finite graph of lifted residues. -/
def Closed (X : ι → Letter) {m : ℕ} (c : Color m → Bool) : Prop :=
  ∀ i, ∀ r : Color (level m (X i)), Primitive (lift r) →
    c (color m (lift r)) = true → c (color m (trim (X i *ᵥ lift r))) = true

/-- Both signs of the target represent the same line. -/
def Pass (X : ι → Letter) (m : ℕ) (s t : Column) : Prop :=
  ∀ c : Color m → Bool, Closed X c → c (color m s) = true →
    c (color m t) = true ∨ c (color m (-t)) = true

/-- Finite quantifiers only. Equivalently one can search the directed
graph rather than enumerate its closed sets. -/
def test [Fintype ι] (X : ι → Letter) (nz : ∀ i, (X i).det ≠ 0)
    (m : ℕ) [NeZero m] (s t : Column) : Bool :=
  letI : ∀ i, NeZero (level m (X i)) := fun i => level_pos (nz i)
  letI : Decidable (Pass X m s t) := by
    unfold Pass Closed Primitive
    infer_instance
  decide (Pass X m s t)

theorem test_eq_true [Fintype ι] (nz : ∀ i, (X i).det ≠ 0) [NeZero m] :
    test X nz m s t = true ↔ Pass X m s t := by
  unfold test
  simp only [decide_eq_true_eq]

variable [NeZero m] {c : Color m → Bool}

theorem Closed.step (h : Closed X c) (i : ι) (nz : (X i).det ≠ 0) (p : Primitive u)
    (inSet : c (color m u) = true) : c (color m (trim (X i *ᵥ u))) = true := by
  let _ := level_pos (m := m) nz
  have lift_eq := lift_color (color (level m (X i)) u)
  have prim := lift_primitive (n := level m (X i)) p
  rw [← image_color nz prim p lift_eq]
  exact h i _ prim (by rw [reduce_color lift_eq]; exact inSet)

private theorem trace (nz : ∀ i, (X i).det ≠ 0) (ps : Primitive s)
    (h : Closed X c) (inSet : c (color m s) = true) (w : List ι) :
    ∃ v : Column, Primitive v ∧ c (color m v) = true ∧
      ∃ k : ℤ, k ≠ 0 ∧ wordProduct X w *ᵥ s = k • v := by
  induction w with
  | nil => exact ⟨s, ps, inSet, 1, one_ne_zero, by simp⟩
  | cons i w ih =>
    obtain ⟨v, pv, mem, k, ne, eq⟩ := ih
    have image := image_ne pv (nz i)
    have nonzero : (content (X i *ᵥ v) : ℤ) ≠ 0 := by
      exact_mod_cast (content_pos image).ne'
    refine ⟨_, trim_primitive image, h.step i (nz i) pv mem, _, mul_ne_zero ne nonzero, ?_⟩
    rw [wordProduct_cons, ← Matrix.mulVec_mulVec, eq, Matrix.mulVec_smul,
      ← smul_smul, trim_spec]

private theorem signs (pu : Primitive u) (pt : Primitive t)
    (eq : u 0 * t 1 = t 0 * u 1) : u = t ∨ u = -t := by
  have sign := ShearEuclidean.coprime_pairs_eq_or_neg_of_cross_eq
    (u 0, u 1) (t 0, t 1) ((primitive_iff _).mp pu) ((primitive_iff _).mp pt) eq
  rcases sign with h | h
  · left
    funext i
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  · right
    funext i
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h

/-- A failed test rules out the orbit even without a congruence subgroup. -/
theorem pass_of_cross (nz : ∀ i, (X i).det ≠ 0) (ps : Primitive s) (pt : Primitive t)
    (w : List ι) (eq : (wordProduct X w *ᵥ s) 0 * t 1 = t 0 * (wordProduct X w *ᵥ s) 1) :
    Pass X m s t := by
  intro c closed mem
  obtain ⟨v, pv, seen, k, kn, hv⟩ := trace nz ps closed mem w
  have collinear : v 0 * t 1 = t 0 * v 1 := by
    rw [hv, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at eq
    apply Int.eq_of_mul_eq_mul_left kn
    linear_combination eq
  rcases signs pv pt collinear with hit | hit
  · exact Or.inl (hit ▸ seen)
  · exact Or.inr (hit ▸ seen)

private def InOrbit (X : ι → Letter) (s : Column) {m : ℕ} (r : Color m) : Prop :=
  ∃ v : Column, Primitive v ∧ color m v = r ∧ Carries X s v

omit [NeZero m] in
private theorem reach (h : Joins X m) (pt : Primitive t)
    (found : InOrbit X s (color m t)) : Carries X s t := by
  obtain ⟨v, pv, eq, path⟩ := found
  exact path.trans (h pv pt eq)

private theorem back (h : Carries X s (-t)) : Carries X s t := by
  obtain ⟨w, k, nz, hw⟩ := h
  exact ⟨w, -k, neg_ne_zero.mpr nz, by rw [hw, neg_smul, smul_neg]⟩

omit [NeZero m] in
/-- The converse is obtained by cutting out the actual reachable colors.
The join to an edge's chosen lift is itself a positive word. -/
theorem carries_of_pass (nz : ∀ i, (X i).det ≠ 0) (h : Joins X m)
    (ps : Primitive s) (pt : Primitive t) (passes : Pass X m s t) : Carries X s t := by
  classical
  let c : Color m → Bool := fun r => decide (InOrbit X s r)
  have spec (r : Color m) : c r = true ↔ InOrbit X s r := decide_eq_true_iff
  have start : c (color m s) = true :=
    (spec _).mpr ⟨s, ps, rfl, [], 1, one_ne_zero, by simp⟩
  have closed : Closed X c := by
    intro i r prim mem
    have path := reach h prim ((spec _).mp mem)
    have image := image_ne prim (nz i)
    have nonzero : (content (X i *ᵥ lift r) : ℤ) ≠ 0 := by
      exact_mod_cast (content_pos image).ne'
    refine (spec _).mpr ⟨_, trim_primitive image, rfl, path.trans ?_⟩
    exact ⟨[i], _, nonzero, by rw [wordProduct_cons, wordProduct_nil, mul_one, trim_spec]⟩
  rcases passes c closed start with yes | yes
  · exact reach h pt ((spec _).mp yes)
  · have pneg : Primitive (-t) := by simpa [Primitive, content] using pt
    exact back (reach h pneg ((spec _).mp yes))

/-- Realizing the color classes suffices for an exact test. -/
theorem Joins.test_iff_carries (h : Joins X m) [Fintype ι] (nz : ∀ i, (X i).det ≠ 0)
    (ps : Primitive s) (pt : Primitive t) : test X nz m s t = true ↔ Carries X s t := by
  rw [test_eq_true]
  refine ⟨carries_of_pass nz h ps pt, ?_⟩
  rintro ⟨w, k, _, hw⟩
  refine pass_of_cross nz ps pt w ?_
  rw [hw, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- The finite test is exact for positive incidence under the covering hypothesis. -/
theorem test_iff_carries [Fintype ι] (nz : ∀ i, (X i).det ≠ 0) (h : Covers X m)
    (ps : Primitive s) (pt : Primitive t) : test X nz m s t = true ↔ Carries X s t :=
  h.joins.test_iff_carries nz ps pt

/-- Integral letters interpreted over the rationals. -/
def rational (X : ι → Letter) : ι → Square (Fin 2) ℚ :=
  (Int.castRingHom ℚ).mapMatrix ∘ X

/-- The only singular generator, with image `s` and kernel `t`. -/
def separator (s t : Column) : Square (Fin 2) ℚ :=
  Matrix.vecMulVec ((Int.castRingHom ℚ) ∘ s) ![(t 1 : ℚ), -(t 0 : ℚ)]

omit [NeZero m] in
theorem mortal_iff_cross (X : ι → Letter) (s t : Column) :
    IsMortal (separatedGenerator (separator s t) (rational X)) ↔
      ∃ w : List ι, (wordProduct X w *ᵥ s) 0 * t 1 = t 0 * (wordProduct X w *ᵥ s) 1 := by
  rw [separator, mortal_adjoin_outer_iff]
  refine exists_congr fun w => ?_
  let f := Int.castRingHom ℚ
  have map : wordProduct (rational X) w = f.mapMatrix (wordProduct X w) :=
    wordProduct_map (f.mapMatrix (m := Fin 2)).toMonoidHom X w
  have row (i : Fin 2) : (wordProduct (rational X) w *ᵥ (f ∘ s)) i =
      ((wordProduct X w *ᵥ s) i : ℚ) := by
    rw [map]
    exact (f.map_mulVec (wordProduct X w) s i).symm
  change ![(t 1 : ℚ), -(t 0 : ℚ)] ⬝ᵥ (wordProduct (rational X) w *ᵥ (f ∘ s)) = 0 ↔ _
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, row,
    neg_mul, ← sub_eq_add_neg, sub_eq_zero, mul_comm (t 1 : ℚ)]
  norm_cast

omit [NeZero m] in
theorem Carries.mortal (path : Carries X s t) :
    IsMortal (separatedGenerator (separator s t) (rational X)) := by
  obtain ⟨w, k, _, hw⟩ := path
  refine (mortal_iff_cross X s t).mpr ⟨w, ?_⟩
  rw [hw, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- At every positive level, a finite negative answer certifies immortality. -/
theorem test_of_mortal [Fintype ι] (nz : ∀ i, (X i).det ≠ 0)
    (ps : Primitive s) (pt : Primitive t)
    (hit : IsMortal (separatedGenerator (separator s t) (rational X))) :
    test X nz m s t = true := by
  obtain ⟨w, eq⟩ := (mortal_iff_cross X s t).mp hit
  exact (test_eq_true nz).mpr (pass_of_cross nz ps pt w eq)

/-- Pointwise joins decide mortality after adjoining a rank-one matrix. -/
theorem Joins.mortal_iff_test (h : Joins X m) [Fintype ι] (nz : ∀ i, (X i).det ≠ 0)
    (ps : Primitive s) (pt : Primitive t) :
    IsMortal (separatedGenerator (separator s t) (rational X)) ↔ test X nz m s t = true :=
  ⟨test_of_mortal nz ps pt, fun yes => ((h.test_iff_carries nz ps pt).mp yes).mortal⟩

/-- One rank-one separator and an arbitrary finite covering alphabet.
No promise on the order or length of a successful word is needed. -/
theorem mortal_iff_test [Fintype ι] (nz : ∀ i, (X i).det ≠ 0) (h : Covers X m)
    (ps : Primitive s) (pt : Primitive t) :
    IsMortal (separatedGenerator (separator s t) (rational X)) ↔ test X nz m s t = true :=
  h.joins.mortal_iff_test nz ps pt

end MatrixMortality.ResidueOrbit
