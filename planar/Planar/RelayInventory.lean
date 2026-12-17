import Planar.RelayTariffs

/-!
# Encoding precisely the admissible drawings
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec
open MatrixMortality ReturnHinge

noncomputable section
open Classical

namespace Search

theorem prime : PrimrecPred Nat.Prime := by
  have test : PrimrecRel fun m n : ℕ => m ∣ n → m = 1 :=
    (PrimrecPred.or (divides.comp fst snd).not (Primrec.eq.comp fst (const 1))).of_eq
      fun x => by simp [imp_iff_not_or]
  exact ((nat_le.comp (const 2) Primrec.id).and
    (test.forall_lt.comp Primrec.id Primrec.id)).of_eq fun _ => Nat.prime_def_lt.symm

/-- The six natural spacings and the two finite coefficient lists. -/
abbrev Rolls := (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × List ℤ × List ℤ

/-- Exactly the side conditions on a drawing before pricing it. -/
def proper (a : Rolls) := 2 ≤ a.1.1 ∧ 2 ≤ a.1.2.1 ∧ 2 ≤ a.1.2.2 ∧
  2 ≤ a.2.1.1 ∧ 2 ≤ a.2.1.2.1 ∧ a.1.2.1+25 ≤ a.2.1.2.2 ∧ ¬2*a.1.1 ∣ a.1.2.1

instance : DecidablePred proper := fun _ => by unfold proper; infer_instance

theorem proper_test : PrimrecPred proper := by
  have frame : Primrec (fun a : Rolls => a.1.1) := fst.comp fst
  have pitch : Primrec (fun a : Rolls => a.1.2.1) := fst.comp (snd.comp fst)
  exact (nat_le.comp (const 2) frame).and ((nat_le.comp (const 2) pitch).and
    ((nat_le.comp (const 2) (snd.comp (snd.comp fst))).and
      ((nat_le.comp (const 2) (fst.comp (fst.comp snd))).and
        ((nat_le.comp (const 2) (fst.comp (snd.comp (fst.comp snd)))).and
          ((nat_le.comp (nat_add.comp pitch (const 25)) (snd.comp (snd.comp (fst.comp snd)))).and
            (divides.comp (nat_mul.comp (const 2) frame) pitch).not)))))

/-- Keep the spacing tests at the decoding boundary. -/
scoped instance rollsCode : Primcodable (Subtype proper) := Primcodable.subtype proper_test

/-- Unpacking a drawing forgets only proofs. -/
def drawingCode : Drawing ≃ Subtype proper where
  toFun a := ⟨((a.frame,a.pitch,a.echo),(a.left,a.right,a.lag),a.taps,a.bed),
    a.length,a.phase,a.twin,a.first,a.second,a.clearance,a.offGrid⟩
  invFun a := ⟨a.val.1.1,a.val.1.2.1,a.val.1.2.2,a.val.2.1.1,a.val.2.1.2.1,
    a.val.2.1.2.2,a.val.2.2.1,a.val.2.2.2,a.property.1,a.property.2.1,
    a.property.2.2.1,a.property.2.2.2.1,a.property.2.2.2.2.1,
    a.property.2.2.2.2.2.1,a.property.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Use the six spacings and the two lists as coordinates. -/
scoped instance drawing : Primcodable Drawing := Primcodable.ofEquiv _ drawingCode

theorem raw : Primrec fun a => (drawingCode a).val :=
  (subtype_val (hp := proper_test)).comp (of_equiv (e := drawingCode))

end Search

end

end Planar.Relay
