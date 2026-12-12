import Planar.March

/-!
# Register identities

The two orders of a beat give the same phase and different digits. The
modulus is a power of five, so the factors two, three and six cancel.
-/

namespace Planar.Drum
open Mortality Sieve

variable {u v w e b s c t : Nat}

theorem header_cut (label : 6*u ≡ c*card s [MOD 5^22])
    (step : 5*u+(2+b)*b ≡ (2+b)*v [MOD width]) : Header s c b v := by
  have head : 5*(6*u) ≡ 5*(c*card s) [MOD 5^23] := label.mul_left' 5
  have short : 6*((2+b)*v) ≡ 6*(5*u+(2+b)*b) [MOD 5^23] :=
    ((Nat.ModEq.symm step).mul_left 6).of_dvd (by decide)
  rw [show 6*((2+b)*v)=(2+b)*(6*v) by ring,
    show 6*(5*u+(2+b)*b)=5*(6*u)+(2+b)*(6*b) by ring] at short
  exact short.trans (head.add_right _)

theorem uv_ink (left : 5*u ≡ 2*v [MOD width])
    (right : 5*v+3 ≡ 3*w [MOD width]) : 25*u+6 ≡ 6*w [MOD width] := by
  have mul := (left.mul_left 5).add_right 6
  rw [show 5*(5*u)+6=25*u+6 by ring,show 5*(2*v)+6=2*(5*v+3) by ring] at mul
  rw [show 6*w=2*(3*w) by ring]
  exact mul.trans (right.mul_left 2)

theorem vh_ink (left : 5*u+3 ≡ 3*v [MOD width])
    (right : 6*v ≡ w [MOD width]) : 10*u+6 ≡ w [MOD width] := by
  rw [show 10*u+6=2*(5*u+3) by ring]
  rw [show 6*v=2*(3*v) by ring] at right
  exact (left.mul_left _).trans right

theorem finish_one (left : 10*u+6 ≡ v [MOD width])
    (right : 5*v ≡ 2*w [MOD width]) : 25*u+15 ≡ w [MOD width] := by
  refine Nat.ModEq.cancel_left_of_coprime (c := 2) (by decide) ?_
  rw [show 2*(25*u+15)=5*(10*u+6) by ring]
  exact (left.mul_left _).trans right

theorem next_entry (prior : 6*u ≡ c*card s [MOD 5^22])
    (step : 6*u ≡ v [MOD width]) : 6*v ≡ (6*c)*card s [MOD 5^22] := by
  rw [mul_assoc 6 c]
  exact (((Nat.ModEq.symm step).of_dvd (by decide : 5^22 ∣ width)).trans prior).mul_left 6

theorem gain_low (gain : Gain c) (label : 6*u ≡ c*card s [MOD 5^22]) :
    Entry u := by
  have low : 6*u%25=c*card s%25 := label.of_dvd (by decide)
  rw [Nat.mul_mod c,card_low] at low
  unfold Entry
  unfold Gain at gain
  omega

theorem head_allowed (gain : Gain c) (label : 6*u ≡ (6*c)*card s [MOD 5^22]) (ok : Entry u) :
    Gain (6*c) := by
  have low : 6*u%25=6*c*card s%25 := label.of_dvd (by decide)
  rw [Nat.mul_mod (6*c),card_low] at low
  unfold Entry at ok
  unfold Gain at gain ⊢
  omega

theorem full_last (code : 25*u+15 ≡ v [MOD width]) (entry : Entry v) : False := by
  have low : (25*u+15)%25=v%25 := code.of_dvd (by decide)
  unfold Entry at entry
  omega

end Planar.Drum
