import Planar.RelayDials

/-!
# The eighteen rational entries
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec
open MatrixMortality ReturnHinge

noncomputable section
open Classical

namespace Search

variable {α : Type} [Primcodable α]

/-- Rational entries as functions of the varying parameters. -/
def Entries (f : α → Square (Fin 3) ℚ) :=
  ∀ i j, Primrec fun a => f a i j

private theorem cut (p : Hinge) :
    p.enter*p.exitChart = !![p.v, p.v*p.b-p.b, 0; 0, 1, 0; 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Hinge.enter,Hinge.exitChart,Matrix.mul_apply,Fin.sum_univ_two,sub_eq_add_neg]

namespace Model
variable {m : α → Rig} (h : Model m)
include h

theorem clock_entries : Entries fun a => (m a).dial.device.clock := by
  have span := minus.comp h.k h.c
  have top := times.comp (negate.comp (raise.comp h.slope (const 2))) h.k
  have trace := times.comp (plus.comp (const 1) (raise.comp h.edge (const 2))) h.beta
  intro i j
  fin_cases i <;> fin_cases j
  · exact h.slope
  · exact const 0
  · exact top
  · exact const 0
  · exact const 1
  · exact const (-1)
  · exact divide.comp (const 1) span
  · exact divide.comp (negate.comp h.c) span
  · exact minus.comp (minus.comp trace (const 1)) h.slope

theorem cut_entries :
    Entries fun a => (m a).dial.device.enter*(m a).dial.device.exitChart := by
  intro i j
  simp only [cut]
  fin_cases i <;> fin_cases j
  · exact h.v
  · exact minus.comp (times.comp h.v h.origin) h.origin
  · exact const 0
  · exact const 0
  · exact const 1
  · exact const 0
  · exact const 0
  · exact const 0
  · exact const 0

end Model

end Search

end

end Planar.Relay
