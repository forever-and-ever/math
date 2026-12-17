import Planar.RelayDivisors

/-!
# Canonical effective rational coordinates
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec

noncomputable section
open Classical

namespace Search

private def reduced (p : ℤ × ℕ) := p.2 ≠ 0 ∧ Nat.Coprime p.1.natAbs p.2

private instance : DecidablePred reduced := fun _ => by unfold reduced; infer_instance

private theorem canonical : PrimrecPred reduced :=
  (Primrec.eq.comp snd (const 0)).not.and
    (Primrec.eq.comp (divisor.comp (magnitude.comp fst) snd) (const 1))

private instance : Primcodable (Subtype reduced) := Primcodable.subtype canonical

private def coords : ℚ ≃ Subtype reduced where
  toFun x := ⟨(x.num,x.den),x.den_ne_zero,x.reduced⟩
  invFun p := ⟨p.val.1,p.val.2,p.property.1,p.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Reduced signed numerator and positive denominator. -/
scoped instance rationalCode : Primcodable ℚ := Primcodable.ofEquiv _ coords

variable {α : Type} [Primcodable α] {f : α → ℚ}

theorem fraction : Primrec f ↔ Primrec (fun x => (f x).num) ∧ Primrec (fun x => (f x).den) := by
  rw [← Primrec.of_equiv_iff coords,← Primrec.subtype_val_iff (hp := canonical)]
  exact ⟨fun h => ⟨fst.comp h,snd.comp h⟩,fun h => h.1.pair h.2⟩

theorem num : Primrec Rat.num := (fraction.mp (Primrec.id (α := ℚ))).1

theorem den : Primrec Rat.den := (fraction.mp (Primrec.id (α := ℚ))).2

theorem divisorSigned : Primrec₂ Int.gcd :=
  (divisor.comp (magnitude.comp fst) (magnitude.comp snd)).to₂

theorem quotient : Primrec₂ Rat.divInt := by
  refine fraction.mpr ⟨?_,?_⟩
  · exact (signedDiv.comp (intMul.comp (sign.comp snd) fst) (divisorSigned.comp snd fst)).of_eq
      fun p => (Rat.num_divInt p.1 p.2).symm
  · refine (Primrec.ite (Primrec.eq.comp snd (const 0)) (const 1)
      (nat_div.comp (magnitude.comp snd) (divisorSigned.comp snd fst))).of_eq ?_
    exact fun p => (Rat.den_divInt p.1 p.2).symm

end Search

end

end Planar.Relay
