import Planar.RelayMortality

/-!
# Matching the planar and general mortality predicates
-/

namespace Planar.Relay
open MatrixMortality Undecidability Mortality

noncomputable section
open Classical

namespace Search

variable {k : ℕ}

/-- The two coordinates are unchanged. The companion lists factors
in application order, so it is the *word* that must be reversed. -/
def planar (f : Fin k → IntMatrix2) : MortalityProblem 2 k :=
  fun i => !![(f i).a, (f i).b; (f i).c, (f i).d]

private def embed (m : Matrix2) : Square (Fin 2) ℚ :=
  !![m.a, m.b; m.c, m.d]

private theorem mul (a b : Matrix2) : embed (a.mul b) = embed a * embed b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [embed,Matrix2.mul,Matrix.mul_apply,Fin.sum_univ_two]

private theorem zero (a : Matrix2) : embed a = 0 ↔ a = Matrix2.zero := by
  cases a
  rw [← Matrix.ext_iff]
  simp [Fin.forall_fin_two,embed,Matrix2.zero,and_assoc]

private theorem product (f : Fin k → IntMatrix2) (w : List (Fin k)) :
    embed (matrixWordProduct (w.map fun i => (f i).cast)) =
      wordProduct (castMatrix ∘ (planar f).matrix) w.reverse := by
  induction w with
  | nil =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [embed,Matrix2.identity]
  | cons a w ih =>
    rw [List.map_cons,matrixWordProduct_cons,mul,ih,List.reverse_cons,wordProduct_append,
      wordProduct_cons,wordProduct_nil,mul_one]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

theorem planar_iff (f : Fin k → IntMatrix2) :
    (planar f).Mortal ↔ IntegerMortal (List.ofFn f) := by
  rw [MortalityProblem.Mortal,← isMortal_cast_iff]
  constructor
  · rintro ⟨w,ne,hit⟩
    refine ⟨w.reverse.map (fun i => (f i).cast),by simpa using ne,?_,?_⟩
    · intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact List.mem_map_of_mem (List.mem_ofFn.mpr ⟨i,rfl⟩)
    · rw [← zero,product,List.reverse_reverse,hit]
  · rintro ⟨w,ne,allowed,hit⟩
    have listed : List.ofFn f = (List.ofFn id).map f := by rw [List.map_ofFn]; rfl
    rw [listed] at allowed
    obtain ⟨xs,_,rfl⟩ := lift_word allowed
    refine ⟨xs.reverse,by simpa using ne,?_⟩
    rwa [← product,zero]

end Search

end

end Planar.Relay
