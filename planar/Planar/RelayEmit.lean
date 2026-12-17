import Planar.RelayScales

/-!
# A computable pair of integer matrices
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec
open MatrixMortality ReturnHinge RationalMatrixClearing Undecidability

noncomputable section
open Classical

namespace Search

private def labels : Fin 2 ≃ Option Unit where
  toFun i := if i = 0 then some () else none
  invFun x := if x.isSome then 0 else 1
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by cases x <;> rfl

private def pair (m : Rig) : Fin 2 → Square (Fin 3) ℚ :=
  ReturnFamily.pairGenerator m.dial.device.clock
    (m.dial.device.enter*m.dial.device.exitChart) ∘ labels

/-- Clock at label zero, cut at label one, scaled independently. -/
def emit (a : Offer) : MortalityProblem 3 2 :=
  clearRationalFamily (pair (instrument a))

theorem emit_primrec : Primrec emit := by
  apply MortalityProblem.primrec
  intro i j k
  fin_cases i
  · exact model.clock_entries.clear j k
  · exact model.cut_entries.clear j k

theorem emit_mortal (a : Offer) : (emit a).Mortal ↔ (instrument a).dead :=
  (clearRationalFamily_mortal_iff (pair (instrument a))).trans
    (isMortal_comp_equiv _ labels)

/-- The promise concerns the ordinary ranks over the field of fractions. -/
def Mixed (A : MortalityProblem 3 2) :=
  (castMatrix (A.matrix 0)).rank = 3 ∧ (castMatrix (A.matrix 1)).rank = 2

theorem emit_mixed (a : Offer) : Mixed (emit a) :=
  ⟨(clear_rank (pair (instrument a) 0)).trans (instrument a).fit.ranks.1,
   (clear_rank (pair (instrument a) 1)).trans (instrument a).fit.ranks.2⟩

/-- One total algorithm supplies the eighteen integers for each input. -/
theorem integer_effective :
    ∃ f : ℕ → MortalityProblem 3 2, Computable f ∧
      ∀ i, Mixed (f i) ∧ ((f i).Mortal ↔ Mortality.SourceMachine.U2Halts i) := by
  obtain ⟨f,e,ok⟩ := selection
  exact ⟨emit ∘ f,emit_primrec.to_comp.comp e,fun i =>
    ⟨emit_mixed _,(emit_mortal _).trans (ok i).halting⟩⟩

end Search

end

end Planar.Relay
