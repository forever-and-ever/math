import Planar.RelayCorners

/-!
# A primitive-recursive check for arbitrary nonempty words
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec
open MatrixMortality Undecidability

noncomputable section
open Classical

namespace Search

variable {α : Type} [Primcodable α] {d k : ℕ}

private abbrev Block (d : ℕ) := Fin d → Fin d → ℤ

private theorem sum {f : α → Fin d → ℤ} (h : ∀ i, Primrec fun a => f a i)
    (s : Finset (Fin d)) : Primrec fun a => ∑ i ∈ s, f a i := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | @insert i s fresh ih =>
    simp only [Finset.sum_insert fresh]
    exact intAdd.comp (h i) ih

private theorem coordinate {f : α → Block d} (h : Primrec f) (i j : Fin d) :
    Primrec fun a => f a i j :=
  (fin_curry.mp ((fin_curry.mp h).comp Primrec.id (const i))).comp Primrec.id (const j)

private def multiply (x y : Block d) : Block d :=
  Matrix.of x * Matrix.of y

private theorem multiplication {x y : α → Block d} (hx : Primrec x) (hy : Primrec y) :
    Primrec fun a => multiply (x a) (y a) := by
  refine MatrixMortality.Primrec.fin_function fun i =>
    MatrixMortality.Primrec.fin_function fun j => ?_
  simp only [multiply,Matrix.mul_apply]
  exact sum (fun l => intMul.comp (coordinate hx i l) (coordinate hy l j)) _

private def runWord (p : MortalityProblem d k) (w : List (Fin k)) : Block d :=
  wordProduct (M := Square (Fin d) ℤ) p.matrix w

private theorem fold (p : MortalityProblem d k) (w : List (Fin k)) :
    w.foldr (fun i z => multiply (p i) z) (fun i j => (1 : Square (Fin d) ℤ) i j) =
      runWord p w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.foldr_cons,ih]
    unfold runWord
    rw [wordProduct_cons]
    rfl

private theorem runWord_primrec : Primrec₂ (@runWord d k) := by
  have letter : Primrec fun z : (MortalityProblem d k × List (Fin k)) × Fin k × Block d =>
      z.1.1 z.2.1 :=
    (fin_curry.mp (fst.comp fst)).comp Primrec.id (fst.comp snd)
  have step := multiplication letter (snd.comp snd)
  have value := list_foldr snd (const (fun i j => (1 : Square (Fin d) ℤ) i j)) step.to₂
  exact value.of_eq fun ⟨p,w⟩ => fold p w

theorem check_word : PrimrecRel fun (p : MortalityProblem d k) (w : List (Fin k)) =>
    w ≠ [] ∧ wordProduct p.matrix w = 0 :=
  (Primrec.eq.comp snd (const [])).not.and
    ((Primrec.eq (α := Block d)).comp (runWord_primrec.comp fst snd) (const (0 : Block d)))

end Search

end

end Planar.Relay
