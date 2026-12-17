import Planar.RelayPinion

/-!
# A primitive-recursively verifiable family contains a working reader
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec
open MatrixMortality ReturnHinge HeptagonalRelay

noncomputable section
open Classical

namespace Search

open Shuttle Scale

theorem mask_price : Primrec fun a => (instrument a).plate.mask := by
  have fast : Primrec fun a => (instrument a).plate.taps :=
    (packing radix_cost (const apron)
      (packing radix_cost (taps.comp specs) (const 0))).of_eq fun a => by
        rw [(issued a).1.identity]; rfl
  have marked := plus.comp fast (raise.comp r_price (nat_sub.comp lag_price (const 1)))
  have both := plus.comp marked (times.comp (raise.comp r_price lag_price) challenge_price)
  have kernel := divide.comp (times.comp twin_price (blade_price.comp x_price))
    (wheel_price.comp x_price)
  exact plus.comp both (times.comp (raise.comp r_price (nat_sub.comp lag_price pitch_price)) kernel)

theorem origin_price : Primrec fun a => (instrument a).plate.base := by
  have bedPrice : Primrec fun a => (instrument a).plate.bed :=
    (plus.comp r_price (times.comp (raise.comp r_price (const 2))
      (packing radix_cost (bed.comp specs) (const 0)))).of_eq fun a => by
        rw [(issued a).1.identity]; rfl
  have delay := raise.comp r_price frame_price
  exact plus.comp (divide.comp (minus.comp bedPrice (times.comp mask_price delay))
    (minus.comp (const 1) delay)) challenge_price

theorem localized : PrimrecRel fun a x => x ∈ (instrument a).place.ring := by
  refine (divides.comp (characteristic.comp fst) (den.comp snd)).not.of_eq ?_
  rintro ⟨a,x⟩
  letI : Fact a.val.2.2.Prime := ⟨a.property.1⟩
  change ¬a.val.2.2 ∣ x.den ↔ x ∈ (instrument a).place.ring
  rw [(issued a).2.2.2]
  exact (local_test x).symm

theorem model : Model instrument where
  q := radix_cost
  frame := frame_price
  radius := (radius.comp specs (fst.comp (snd.comp offer))).of_eq fun a => (issued a).2.1.symm
  mask := mask_price
  base := origin_price
  gain := times.comp twin_price (gear_price.comp x_price)
  edge := rim_price.comp x_price
  ring := localized

theorem supplied (g : Scale) (target : ℕ) (high : 180*beat ≤ target) :
    ∃ u : Offer, ∃ a b, Patrol (instrument u) g target a ∧ Funding (instrument u) g target b := by
  obtain ⟨c⟩ := angles g target
  obtain ⟨p,large,primeAt⟩ := Nat.exists_infinite_primes (c.drawing.primeFloor c.allowance)
  let u : Offer := ⟨(c.drawing,c.allowance,p),primeAt,large⟩
  have built : c.drawing.Built c.allowance (instrument u) := (issued u).1
  exact ⟨u,built.tables high⟩

end Search

end

end Planar.Relay
