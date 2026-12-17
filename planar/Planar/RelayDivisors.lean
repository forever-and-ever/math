import Planar.RelayAccord

/-!
# Effective divisibility and signed quotients
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec

noncomputable section
open Classical

namespace Search

theorem divides : PrimrecRel fun x y : ℕ => x ∣ y :=
  (Primrec.eq.comp (nat_mod.comp snd fst) (const 0)).of_eq
    fun _ => Nat.dvd_iff_mod_eq_zero.symm

theorem divisor : Primrec₂ Nat.gcd := by
  have test : PrimrecRel fun p : ℕ × ℕ => fun k : ℕ => k ∣ p.1 ∧ k ∣ p.2 :=
    (divides.comp snd (fst.comp fst)).and (divides.comp snd (snd.comp fst))
  refine (nat_findGreatest (nat_add.comp fst snd) test).to₂.of_eq fun x y => ?_
  rw [Nat.findGreatest_eq_iff]
  refine ⟨?_,fun _ => ⟨Nat.gcd_dvd_left x y,Nat.gcd_dvd_right x y⟩,?_⟩
  · rcases Nat.eq_zero_or_pos x with rfl|pos
    · simp
    · exact (Nat.gcd_le_left _ pos).trans (Nat.le_add_right ..)
  · intro k gt le common
    have d := Nat.dvd_gcd common.1 common.2
    have pos : 0 < x.gcd y := by
      rcases Nat.eq_zero_or_pos x with rfl|pos
      · simpa using (show 0 < y by omega)
      · exact Nat.gcd_pos_of_pos_left _ pos
    exact gt.not_ge (Nat.le_of_dvd pos d)

theorem magnitude : Primrec Int.natAbs :=
  (intCasesOn Primrec.id snd.to₂ (Primrec.succ.comp snd).to₂).of_eq fun z => by cases z <;> rfl

theorem sign : Primrec Int.sign := by
  have raw : Primrec (fun x : ℕ => (if x = 0 then 0 else 1 : ℤ)) :=
    Primrec.ite (Primrec.eq.comp Primrec.id (const 0)) (const 0) (const 1)
  refine (intCasesOn Primrec.id (raw.comp snd).to₂ (.const (-1))).of_eq fun z => ?_
  cases z with
  | ofNat n => cases n <;> rfl
  | negSucc => rfl

theorem signedDiv : Primrec₂ fun (a : ℤ) (b : ℕ) => a / b := by
  have positive : Primrec (fun p : (ℤ × ℕ) × ℕ => ((p.2 / p.1.2 : ℕ) : ℤ)) :=
    intOfNat.comp (nat_div.comp snd (snd.comp fst))
  have negative := (intNegSucc.comp (nat_div.comp snd (snd.comp (fst (α := ℤ × ℕ))))).to₂
  have raw := intCasesOn fst positive.to₂ negative
  have out := Primrec.ite (Primrec.eq.comp snd (const 0)) (const (0:ℤ)) raw
  refine out.to₂.of_eq fun a b => ?_
  by_cases zero : b = 0
  · simp [zero]
  · rw [if_neg zero]
    cases a with
    | ofNat n => exact Int.natCast_ediv n b
    | negSucc n =>
      rw [Int.negSucc_ediv n (by omega)]
      exact (Int.negSucc_eq _).trans (by rw [Int.natCast_ediv]; rfl)

end Search

end

end Planar.Relay
