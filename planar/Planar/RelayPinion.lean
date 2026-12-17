import Planar.RelayModel

/-!
# Rational response of the issued plate
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec
open MatrixMortality ReturnHinge HeptagonalRelay

noncomputable section
open Classical

namespace Search

theorem tooth_price : Primrec tooth :=
  plus.comp (plus.comp (const 1) Primrec.id) (raise.comp Primrec.id (const 2))

theorem hub_price : Primrec hub := plus.comp (const 1) (raise.comp Primrec.id (const 2))

theorem wheel_price : Primrec wheel := by
  have power (n : ℕ) := raise.comp Primrec.id (const n)
  have third := plus.comp tooth_price (power 3)
  exact plus.comp (plus.comp (plus.comp third (power 4)) (power 5)) (power 6)

theorem blade_price : Primrec blade := by
  have power (n : ℕ) := raise.comp Primrec.id (const n)
  have low := plus.comp (minus.comp (const (-1)) Primrec.id) (power 2)
  exact minus.comp (minus.comp (plus.comp low (power 4)) (power 5)) (power 6)

theorem gear_price : Primrec gear := divide.comp (times.comp tooth_price hub_price) wheel_price

theorem rim_price : Primrec rim := divide.comp (negate.comp tooth_price) hub_price

theorem specs : Primrec fun a : Offer => a.val.1 := fst.comp offer

theorem characteristic : Primrec fun a : Offer => a.val.2.2 := snd.comp (snd.comp offer)

theorem radix_cost : Primrec fun a => (instrument a).q :=
  (base_digit.comp (scale.comp specs (fst.comp (snd.comp offer))) characteristic).of_eq
    fun a => (issued a).2.2.1.symm

theorem r_price : Primrec fun a => (instrument a).r := raise.comp radix_cost (const 7)

theorem frame_price : Primrec fun a => (instrument a).plate.frame :=
  ((fst.comp (fst.comp raw)).comp specs).of_eq fun a => by rw [(issued a).1.identity]; rfl

theorem pitch_price : Primrec fun a => (instrument a).plate.pitch :=
  ((fst.comp (snd.comp (fst.comp raw))).comp specs).of_eq fun a => by
    rw [(issued a).1.identity]; rfl

theorem lag_price : Primrec fun a => (instrument a).plate.lag :=
  ((snd.comp (snd.comp (fst.comp (snd.comp raw)))).comp specs).of_eq fun a => by
    rw [(issued a).1.identity]; rfl

theorem x_price : Primrec fun a => (instrument a).plate.x := raise.comp r_price pitch_price

theorem twin_price : Primrec fun a => (instrument a).plate.twin := by
  have pos : Primrec fun a => (instrument a).plate.echo :=
    ((snd.comp (snd.comp (fst.comp raw))).comp specs).of_eq fun a => by
      rw [(issued a).1.identity]; rfl
  exact plus.comp (const 1) (raise.comp r_price pos)

theorem challenge_price : Primrec fun a => (instrument a).plate.challenge := by
  have lo : Primrec fun a => (instrument a).plate.left :=
    ((fst.comp (fst.comp (snd.comp raw))).comp specs).of_eq fun a => by
      rw [(issued a).1.identity]; rfl
  have hi : Primrec fun a => (instrument a).plate.right :=
    ((fst.comp (snd.comp (fst.comp (snd.comp raw)))).comp specs).of_eq fun a => by
      rw [(issued a).1.identity]; rfl
  exact minus.comp (negate.comp (raise.comp r_price lo)) (raise.comp r_price hi)

end Search

end

end Planar.Relay
