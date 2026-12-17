import MatrixMortality.CongruenceBlindOrbit

/-!
# A finite rotation as a third letter

The three-letter language below is unrestricted. A choice at the initial
point, rather than an automaton on the word, accounts for the remaining
coset. All scalar representatives are nonzero multiples.
-/

namespace MatrixMortality.TorsionFold

open CongruenceBlindOrbit
open scoped Matrix

local notation "Plate" => Square₂ ℚ

/-- Positive words with the empty word and all nonzero scalar representatives. -/
def words (G : Set Plate) : Submonoid Plate where
  carrier := {W | ∃ r : ℚ, r ≠ 0 ∧ r • W ∈ Submonoid.closure G}
  one_mem' := ⟨1,one_ne_zero,by rw [one_smul]; exact Submonoid.one_mem _⟩
  mul_mem' := by
    rintro A B ⟨r,hr,a⟩ ⟨s,hs,b⟩
    refine ⟨s*r,mul_ne_zero hs hr,?_⟩
    simpa only [Matrix.smul_mul, Matrix.mul_smul, smul_smul] using
      (Submonoid.closure G).mul_mem a b

variable {G : Set Plate} {A B S R W : Plate}

theorem letter (a : A ∈ G) : A ∈ words G :=
  ⟨1,one_ne_zero,by rw [one_smul]; exact Submonoid.subset_closure a⟩

theorem scale {r : ℚ} (hr : r ≠ 0) (a : r • A ∈ words G) : A ∈ words G := by
  obtain ⟨s,hs,mem⟩ := a
  exact ⟨s*r,mul_ne_zero hs hr,by rwa [← smul_smul]⟩

private theorem scale_right {r : ℚ} (hr : r ≠ 0)
    (a : r • W ∈ words G ∨ ∃ U ∈ words G, r • W = U * R) :
    W ∈ words G ∨ ∃ U ∈ words G, W = U * R := by
  rcases a with h | ⟨U,mem,eq⟩
  · exact .inl (scale hr h)
  · have undo (Z : Plate) : r⁻¹ • r • Z = Z := inv_smul_smul₀ hr Z
    refine .inr ⟨r⁻¹ • U,scale hr ?_,?_⟩
    · rwa [smul_inv_smul₀ hr]
    · rw [Matrix.smul_mul, ← eq, undo]

/-- Both inclusions, at the level of the full matrix language. -/
def Folds (S A B R : Plate) : Prop :=
  ∀ W, W ∈ words {S,A} ↔
    W ∈ words {A,B,S*S} ∨ ∃ U ∈ words {A,B,S*S}, W = U * R

theorem fold (rotation : R ∈ words {S,A}) (extra : B ∈ words {S,A})
    (odd : ∃ U ∈ words {A,B,S*S}, S = U * R)
    (even : R * S ∈ words {A,B,S*S}) (pair : R * A ∈ words {A,B,S*S}) :
    Folds S A B R := by
  let M := words {A,B,S*S}
  have a : A ∈ M := letter (by simp)
  intro W
  constructor
  · rintro ⟨r,hr,raw⟩
    refine scale_right hr ?_
    generalize r • W = T at raw ⊢
    induction raw using Submonoid.closure_induction_right with
    | one => exact .inl M.one_mem
    | mul_right X _ Y hy ih =>
      rcases Set.mem_insert_iff.mp hy with hs | ha
      · subst Y
        rcases ih with mem | ⟨Z,hz,rfl⟩
        · obtain ⟨U,hU,eq⟩ := odd
          exact .inr ⟨X * U,M.mul_mem mem hU,congrArg (X * ·) eq |>.trans
            (Matrix.mul_assoc X U R).symm⟩
        · exact .inl (by rw [Matrix.mul_assoc]; exact M.mul_mem hz even)
      · have eq : Y = A := Set.mem_singleton_iff.mp ha
        subst Y
        rcases ih with mem | ⟨Z,hz,rfl⟩
        · exact .inl (M.mul_mem mem a)
        · exact .inl (by rw [Matrix.mul_assoc]; exact M.mul_mem hz pair)
  · have sub : M ≤ words {S,A} := by
      have h : Submonoid.closure {A,B,S*S} ≤ words {S,A} := by
        refine Submonoid.closure_le.mpr ?_
        intro Y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl | rfl
        · exact letter (by simp)
        · exact extra
        · exact (words {S,A}).mul_mem (letter (by simp)) (letter (by simp))
      rintro Y ⟨r,hr,mem⟩
      exact scale hr (h mem)
    rintro (h | ⟨U,mem,rfl⟩)
    · exact sub h
    · exact (words {S,A}).mul_mem (sub mem) rotation

/-- Rotation sending ∞ to −1, then 0, then 1. -/
def four : Plate := !![1,1; -1,1]
/-- Rotation sending ∞ to −2, then −1, −1/2, 0 and 1. -/
def six : Plate := !![2,1; -1,1]

/-- Order four leaves the product of the affine slopes equal to two. -/
theorem four_fold (v : ℚ) (nz : v ≠ 0) :
    Folds four !![v,1; 0,1] !![2/v,-1; 0,1] four := by
  let A : Plate := !![v,1; 0,1]
  let B : Plate := !![2/v,-1; 0,1]
  let N := words {four,A}
  let M := words {A,B,four*four}
  have s : four ∈ N := letter (by simp)
  have c : four * four ∈ M := letter (by simp)
  refine fold s ?_ ⟨1,M.one_mem,(one_mul _).symm⟩ c ?_
  · have eq : (-2*v) • B = four * A * (four * four) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A,B,four,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp <;> ring
    exact scale (mul_ne_zero (by decide) nz) (eq ▸ N.mul_mem
      (N.mul_mem s (letter (by simp))) (N.mul_mem s s))
  · have eq : (2/v) • (four * A) = B * (four * four) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A,B,four,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp <;> ring
    exact scale (div_ne_zero (by decide) nz) (eq ▸ M.mul_mem (letter (by simp)) c)

/-- The order-six fold uses the square as a ternary rotation and the cube
as a choice at the initial point. Its slope product is three quarters. -/
theorem six_fold (v : ℚ) (nz : v ≠ 0) :
    Folds six !![v,v-1/2; 0,1] !![3/(4*v),-1/2; 0,1] (six*six*six) := by
  let A : Plate := !![v,v-1/2; 0,1]
  let B : Plate := !![3/(4*v),-1/2; 0,1]
  let C := six * six
  let R := C * six
  let N := words {six,A}
  let M := words {A,B,C}
  have s : six ∈ N := letter (by simp)
  have c : C ∈ M := letter (by simp)
  have rot : R ∈ N := N.mul_mem (N.mul_mem s s) s
  refine fold rot ?_ ?_ (by rw [Matrix.mul_assoc]; exact M.mul_mem c c) ?_
  · have eq : (-18*v) • B = R * A * C := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A,B,R,C,six,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp <;> ring
    exact scale (mul_ne_zero (by decide) nz) (eq ▸ N.mul_mem
      (N.mul_mem rot (letter (by simp))) (N.mul_mem s s))
  · have eq : six = ((-27:ℚ)⁻¹ • (C*C)) * R := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [R,C,six,Matrix.mul_apply,Fin.sum_univ_two]
    refine ⟨_,?_,eq⟩
    exact scale (by decide : (-27:ℚ) ≠ 0)
      (by rw [smul_inv_smul₀ (by decide : (-27:ℚ) ≠ 0)]; exact M.mul_mem c c)
  · have eq : (3/(2*v)) • (R * A) = B * (C*C) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A,B,R,C,six,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp <;> ring
    exact scale (div_ne_zero (by decide) (mul_ne_zero (by decide) nz))
      (eq ▸ M.mul_mem (letter (by simp)) (M.mul_mem c c))

end MatrixMortality.TorsionFold
