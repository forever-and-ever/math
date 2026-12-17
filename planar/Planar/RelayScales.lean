import Planar.RelayEntries
import MatrixMortality.RationalMatrixClearing
import MatrixMortality.Undecidability.Problems

/-!
# Clearing denominators effectively, with no loss of rank
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec
open MatrixMortality ReturnHinge RationalMatrixClearing Undecidability

noncomputable section
open Classical

namespace Search

variable {α : Type} [Primcodable α] {f : α → Square (Fin 3) ℚ}

private theorem triple {u : α → Fin 3 → ℕ} (h : ∀ i, Primrec fun a => u a i) :
    Primrec fun a => ∏ i, u a i := by
  simp only [Fin.prod_univ_three]
  exact nat_mul.comp (nat_mul.comp (h 0) (h 1)) (h 2)

theorem Entries.scale (h : Entries f) : Primrec fun a => matrixDenominator (f a) :=
  triple fun i => triple fun j => den.comp (h i j)

theorem Entries.clear (h : Entries f) (i j : Fin 3) :
    Primrec fun a => clearRationalMatrix (f a) i j :=
  intMul.comp (intOfNat.comp (nat_div.comp h.scale (den.comp (h i j)))) (num.comp (h i j))

theorem clear_rank (A : Square (Fin 3) ℚ) : (castMatrix (clearRationalMatrix A)).rank = A.rank := by
  rw [castMatrix_clearRationalMatrix]
  exact rank_scale _ (by exact_mod_cast matrixDenominator_ne_zero A)

end Search

end

end Planar.Relay
