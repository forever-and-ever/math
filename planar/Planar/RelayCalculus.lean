import Planar.RelayFraction

/-!
# Primitive recursion on rational numbers
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec

noncomputable section
open Classical

namespace Search

theorem integer : Primrec (fun i : ℤ => (i:ℚ)) :=
  (quotient.comp Primrec.id (const 1)).of_eq Rat.divInt_one

theorem natural : Primrec (fun n : ℕ => (n:ℚ)) :=
  (integer.comp intOfNat).of_eq fun n => by simp

theorem bottom : Primrec (fun x : ℚ => (x.den:ℤ)) := intOfNat.comp den

theorem plus : Primrec₂ (fun x y : ℚ => x+y) := by
  have firstTerm := intMul.comp (num.comp fst) (bottom.comp snd)
  have secondTerm := intMul.comp (num.comp snd) (bottom.comp fst)
  refine (quotient.comp (intAdd.comp firstTerm secondTerm)
    (intMul.comp (bottom.comp fst) (bottom.comp snd))).to₂.of_eq fun x y => ?_
  rw [← Rat.divInt_add_divInt _ _ (by exact_mod_cast x.den_ne_zero)
    (by exact_mod_cast y.den_ne_zero),Rat.num_divInt_den,Rat.num_divInt_den]

theorem times : Primrec₂ (fun x y : ℚ => x*y) := by
  refine (quotient.comp (intMul.comp (num.comp fst) (num.comp snd))
    (intMul.comp (bottom.comp fst) (bottom.comp snd))).to₂.of_eq fun x y => ?_
  rw [← Rat.divInt_mul_divInt,Rat.num_divInt_den,Rat.num_divInt_den]

theorem negate : Primrec (fun x : ℚ => -x) :=
  (quotient.comp (intNeg.comp num) bottom).of_eq fun x => (Rat.neg_def x).symm

theorem minus : Primrec₂ (fun x y : ℚ => x-y) :=
  (plus.comp fst (negate.comp snd)).to₂.of_eq fun _ _ => (sub_eq_add_neg ..).symm

theorem inverse : Primrec (fun x : ℚ => x⁻¹) :=
  (quotient.comp bottom num).of_eq fun x => (Rat.inv_def x).symm

theorem divide : Primrec₂ (fun x y : ℚ => x/y) :=
  (times.comp fst (inverse.comp snd)).to₂.of_eq fun _ _ => (div_eq_mul_inv ..).symm

theorem raise : Primrec₂ (fun (x : ℚ) (n : ℕ) => x^n) := by
  have step : Primrec₂ (fun p : ℚ × ℕ => fun x : ℚ => x*p.1) :=
    times.comp snd (fst.comp fst)
  refine (snd.nat_iterate (const 1) step).to₂.of_eq fun x n => ?_
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',ih,pow_succ]

theorem nonnegative : PrimrecPred (fun z : ℤ => 0 ≤ z) := by
  have q := (Primrec.eq.comp sign (const (-1))).not
  exact q.of_eq fun z => by rw [Int.sign_eq_neg_one_iff_neg,not_lt]

theorem order : PrimrecRel (fun x y : ℚ => x ≤ y) :=
  (nonnegative.comp (num.comp (minus.comp snd fst))).of_eq
    fun _ => Rat.num_nonneg.trans sub_nonneg

theorem absolute : Primrec (fun x : ℚ => |x|) :=
  (Primrec.ite (order.comp (const 0) Primrec.id) Primrec.id negate).of_eq
    fun x => by
      split
      · next h => exact (abs_of_nonneg h).symm
      · next h => exact (abs_of_neg (lt_of_not_ge h)).symm

end Search

end

end Planar.Relay
