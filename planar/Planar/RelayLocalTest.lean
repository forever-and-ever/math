import Planar.RelayTerms

/-!
# The exact denominator test and packed signed polynomials
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec
open MatrixMortality ReturnHinge

noncomputable section
open Classical

namespace Search

theorem local_test {p : ℕ} [hp : Fact p.Prime] (x : ℚ) :
    x ∈ Place.integers p ↔ ¬p ∣ x.den := by
  constructor
  · intro localAt
    have unit := Vacuum.primitive localAt
    exact hp.out.coprime_iff_not_dvd.mp (Nat.isCoprime_iff_coprime.mp unit)
  · intro clear
    have nd : ¬(p:ℤ) ∣ (x.den:ℤ) := by exact_mod_cast clear
    have inv : ((x.den:ℤ):ℚ)⁻¹ ∈ Place.integers p := by
      change 0 ≤ padicValRat p _
      rw [padicValRat.inv,(PadicValuation.intCast_isUnit_of_not_dvd nd).2]
      simp
    have top : (x.num:ℚ) ∈ Place.integers p := by
      simpa only [zsmul_eq_mul,mul_one] using
        (Place.integers p).zsmul_mem (Place.integers p).one_mem x.num
    have product := (Place.integers p).mul_mem top inv
    simpa only [← div_eq_mul_inv,Int.cast_natCast,Rat.num_div_den] using product

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

theorem packing {q : α → ℚ} {ds : α → List ℤ} {x : α → ℚ} (hq : Primrec q)
    (hd : Primrec ds) (hx : Primrec x) : Primrec fun a => pack (q a) (ds a) (x a) := by
  have step : Primrec₂ fun a => fun p : ℤ × ℚ => (p.1:ℚ)+(q a)^7*p.2 :=
    plus.comp (integer.comp (fst.comp snd)) (times.comp
      (raise.comp (hq.comp fst) (const 7)) (snd.comp snd))
  refine (list_foldr hd hx step).of_eq fun a => ?_
  induction ds a with
  | nil => rfl
  | cons d t ih => rw [List.foldr_cons,ih,pack]

theorem replicate {u : β} {k : α → ℕ} (p : Primrec k) :
    Primrec fun x => List.replicate (k x) u := by
  have step : Primrec₂ fun _ : α => fun l : List β => u :: l :=
    list_cons.comp (const u) snd
  refine (p.nat_iterate (const []) step).of_eq fun a => ?_
  induction k a with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,List.replicate_succ]

theorem base_digit : Primrec₂ radix :=
  divide.comp (negate.comp (natural.comp snd))
    (plus.comp (times.comp (natural.comp fst) (natural.comp snd)) (const 1))

end Search

end

end Planar.Relay
