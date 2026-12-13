import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import MatrixMortality.Undecidability.PlanarReduction

/-!
# The decidable border of the mortality table

The scalar row tests the generators. The single-generator column tests
one fixed power by Cayley–Hamilton. At (2,2) the bound instead comes
from the two initial values of a scalar recurrence.
-/

namespace MatrixMortality.Undecidability
open PlanarLift

private theorem scalar (k : ℕ) : PrimrecPred (MortalityProblem.Mortal (d := 1) (k := k)) := by
  have test (a : Fin k) :=
    Primrec.eq.comp (MortalityProblem.entry_primrec (d := 1) a 0 0) (Primrec.const 0)
  refine (finite_search test).of_eq fun x => ?_
  let g := Matrix.reindex finOneEquiv finOneEquiv ∘ x.matrix
  refine Iff.trans ?_ (isMortal_reindex_iff finOneEquiv x.matrix)
  have eq (a : Fin k) : g a = 0 ↔ x a 0 0 = 0 := by
    rw [unitSquare_eq_zero_iff]
    exact Iff.rfl
  constructor
  · rintro ⟨a,z⟩
    exact ⟨[a],by simp,by rw [wordProduct_cons,wordProduct_nil,mul_one]; exact (eq a).mpr z⟩
  · rintro ⟨w,_,z⟩
    obtain ⟨a,_,h⟩ := (wordProduct_unitSquare_eq_zero_iff g w).mp z
    exact ⟨a,(eq a).mp h⟩

private theorem single {d : ℕ} (x : MortalityProblem d 1) :
    x.Mortal ↔ (x.matrix 0)^d = 0 := by
  let A := x.matrix 0
  have power (w : List (Fin 1)) : wordProduct x.matrix w = A^w.length := by
    have eq : x.matrix = fun _ => A := funext fun i => congrArg x.matrix (Subsingleton.elim i 0)
    rw [eq,wordProduct_const]
  constructor
  · rintro ⟨w,_,z⟩
    have nil : IsNilpotent A := ⟨w.length,(power w).symm.trans z⟩
    have ch := sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent nil).eq_zero
    simpa only [ch,Fintype.card_fin,Polynomial.aeval_X_pow] using A.aeval_self_charpoly
  · intro z
    refine ⟨List.replicate (d+1) 0,by simp,?_⟩
    rw [power,List.length_replicate,pow_succ,show A^d = 0 from z,zero_mul]

private theorem sum {α β : Type} [Primcodable α] [Fintype β]
    {a : α → β → ℚ} (eff : ∀ i, Entry fun x => a x i) :
    Entry fun x => ∑ i, a x i := by
  classical
  have scan (s : Finset β) : Entry fun x => ∑ i ∈ s, a x i := by
    induction s using Finset.induction with
    | empty => simpa only [Finset.sum_empty] using (Entry.const (α := α) 0)
    | insert i s fresh ih =>
      simp only [Finset.sum_insert fresh]
      exact (eff i).add ih
  exact scan Finset.univ

private theorem unary (d : ℕ) : PrimrecPred (MortalityProblem.Mortal (d := d) (k := 1)) := by
  have power (n : ℕ) (i j : Fin d) :
      Entry fun x : MortalityProblem d 1 => ((((x.matrix 0)^n) i j : ℤ) : ℚ) := by
    induction n generalizing j with
    | zero =>
      simp only [pow_zero]
      exact Entry.const _
    | succ n ih =>
      simp only [pow_succ,Matrix.mul_apply,Int.cast_sum,Int.cast_mul]
      exact sum fun k => (ih k).mul (Entry.int (MortalityProblem.entry_primrec 0 k j))
  have off (p : Fin d × Fin d) := (power d p.1 p.2).zero.not
  refine (finite_search off).not.of_eq fun x => ?_
  simp only [not_exists,not_ne_iff,Int.cast_eq_zero,single]
  exact ⟨fun h => Matrix.ext (fun i j => h (i,j)),fun h p => congrFun (congrFun h p.1) p.2⟩

/-- All three decidable regions, in the same input encoding as the lower bounds. -/
theorem mortality_decidable {d k : ℕ} (border : d = 1 ∨ k = 1 ∨ d = 2 ∧ k = 2) :
    PrimrecPred (MortalityProblem.Mortal (d := d) (k := k)) := by
  rcases border with rfl|rfl|⟨rfl,rfl⟩
  · exact scalar k
  · exact unary d
  · exact pair_primrec

end MatrixMortality.Undecidability
