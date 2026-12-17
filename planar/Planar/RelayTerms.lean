import Planar.RelayInventory

/-!
# From an integer drawing to the admissible primes
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec
open MatrixMortality ReturnHinge

noncomputable section
open Classical

namespace Search

open HeptagonalRelay

theorem letter_mass : Primrec Drawing.mass := by
  have step : Primrec₂ fun _ : List ℤ => fun p : ℤ × ℕ => p.1.natAbs+p.2 :=
    nat_add.comp (magnitude.comp (fst.comp snd)) (snd.comp snd)
  refine (list_foldr Primrec.id (const 0) step).of_eq fun l => ?_
  induction l with
  | nil => rfl
  | cons d t ih => exact congrArg (d.natAbs+·) ih

theorem taps : Primrec Drawing.taps := fst.comp (snd.comp (snd.comp raw))

theorem bed : Primrec Drawing.bed := snd.comp (snd.comp (snd.comp raw))

theorem budget : Primrec Drawing.budget :=
  nat_add.comp (letter_mass.comp taps) (letter_mass.comp bed)

theorem fee : Primrec fun a : Drawing => Plate.fee a.budget :=
  nat_add.comp (nat_mul.comp (const 4) budget) (const 100)

theorem radius : Primrec₂ Drawing.radius :=
  nat_add.comp (nat_add.comp snd (nat_mul.comp (const 2) (fee.comp fst))) (const 4)

/-- Bound needed for overlapping writes. -/
def quota (a : Drawing) (B : ℕ) := 2*(a.radius B+21*(Plate.fee a.budget+1))

theorem quota_cost : Primrec₂ quota :=
  nat_mul.comp (const 2) (nat_add.comp radius (nat_mul.comp (const 21)
    (nat_add.comp (fee.comp fst) (const 1))))

theorem scale : Primrec₂ Drawing.scale :=
  nat_mul.comp (const 51859) (separation_cost.comp (fee.comp fst) quota_cost)

theorem primeFloor : Primrec₂ Drawing.primeFloor := by
  have scaleCost := reserve_cost.comp scale
  have cap := allowance_cost.comp (nat_add.comp (nat_mul.comp (const 2)
    (fee.comp fst)) (const 1)) quota_cost
  exact nat_add.comp (const 50000) (nat_mul.comp (const 4)
    (nat_add.comp (nat_add.comp scaleCost cap) (const 10)))

/-- The prime must support the entire requested allowance. -/
def eligible (a : Drawing × ℕ × ℕ) := a.2.2.Prime ∧ a.1.primeFloor a.2.1 ≤ a.2.2

instance : DecidablePred eligible := fun _ => by unfold eligible; infer_instance

theorem eligible_test : PrimrecPred eligible :=
  (prime.comp (snd.comp snd)).and (nat_le.comp (primeFloor.comp fst (fst.comp snd)) (snd.comp snd))

/-- A drawing, an arbitrary allowance, and an admissible prime. -/
abbrev Offer := Subtype eligible

/-- The numerical checks are part of the code. -/
scoped instance offerCode : Primcodable Offer := Primcodable.subtype eligible_test

theorem offer : Primrec (fun a : Offer => a.val) := subtype_val (hp := eligible_test)

/-- Any rig realizing the offer. Its observable data are forced. -/
def instrument (a : Offer) := Classical.choose (a.val.1.issue a.val.2.1 a.property.1 a.property.2)

theorem issued (a : Offer) :
    letI : Fact a.val.2.2.Prime := ⟨a.property.1⟩
    a.val.1.Built a.val.2.1 (instrument a) ∧ (instrument a).radius = a.val.1.radius a.val.2.1 ∧
      (instrument a).q = radix (a.val.1.scale a.val.2.1) a.val.2.2 ∧
        (instrument a).place.ring = Place.integers a.val.2.2 :=
  Classical.choose_spec (a.val.1.issue a.val.2.1 a.property.1 a.property.2)

end Search

end

end Planar.Relay
