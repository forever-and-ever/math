import Planar.RelayQuotation

/-!
# Effective operations at an affine cut
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec
open MatrixMortality ReturnHinge

noncomputable section
open Classical

namespace Search

/-- Both coefficients of an open read. -/
def beamCode : Beam ≃ ℚ × ℚ where
  toFun x := (x.bias,x.rate)
  invFun p := ⟨p.1,p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Use the two reduced rational coordinates. -/
scoped instance beam : Primcodable Beam := Primcodable.ofEquiv _ beamCode

theorem bias : Primrec Beam.bias := fst.comp (of_equiv (e := beamCode))

theorem rate : Primrec Beam.rate := snd.comp (of_equiv (e := beamCode))

theorem point : Primrec₂ Beam.mk :=
  (of_equiv_iff beamCode).mp (fst.pair snd)

theorem constant : Primrec Beam.fixed := point.comp Primrec.id (const 0)

theorem adjust : Primrec₂ Beam.add :=
  point.comp (plus.comp (bias.comp fst) snd) (rate.comp fst)

theorem evaluate : Primrec₂ Beam.eval :=
  plus.comp (bias.comp fst) (times.comp (rate.comp fst) snd)

theorem compose : Primrec₂ Beam.apply :=
  point.comp (evaluate.comp fst (bias.comp snd)) (times.comp (rate.comp fst) (rate.comp snd))

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

namespace Model

variable {m : α → Rig} (h : Model m)
include h

theorem source : Primrec fun a => Beam.source (m a) := point.comp h.base (negate.comp h.gain)

theorem sink {z : α → Beam} (p : Primrec z) : Primrec fun a => Beam.sink (m a) (z a) :=
  compose.comp h.source (adjust.comp p h.delta)

theorem prepending {l : α → List ℤ} {x : α → Beam} (p : Primrec l) (v : Primrec x) :
    Primrec fun a => Beam.prepend (m a) (l a) (x a) :=
  point.comp (packing h.q p (bias.comp v))
    (times.comp (raise.comp h.r (list_length.comp p)) (rate.comp v))

theorem paid {x : α → Beam} (v : Primrec x) :
    PrimrecPred fun a => Beam.Paid (m a) (x a) := by
  have b := natural.comp h.radius
  have fixedCost := h.meter b (bias.comp v)
  have moving := h.meter (divide.comp b (const 1000000)) (rate.comp v)
  exact (fixedCost.and moving).of_eq fun _ =>
    ⟨fun p => ⟨p.1,p.2⟩,fun p => ⟨p.constant,p.variablePart⟩⟩

end Model

end Search

end

end Planar.Relay
